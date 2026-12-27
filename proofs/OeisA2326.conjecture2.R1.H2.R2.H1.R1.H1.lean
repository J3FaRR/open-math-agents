import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1

/-!
Vacuous for `p ≤ 300`: no prime `p ≤ 300` has `p ^ 2 ∣ 2 ^ (p / 2) - 1`
(the base-2 Wieferich primes start at 1093). Checked prime by prime.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1.H1 := by
  intro p hp hprime _ hdvd
  exfalso
  have key : ∀ q < 301, q.Prime → ¬ q ^ 2 ∣ 2 ^ (q / 2) - 1 := by decide
  exact key p (by omega) hprime hdvd
