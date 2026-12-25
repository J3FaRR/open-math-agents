import OMAReductions.R_oeis_a375575_R1_H2_R1

-- Step oeis-a375575.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a375575.R1.H2.R1
-- Credit: @J3FaRR
-- The hypotheses on the bound variable contradict each other, so the step holds vacuously.
-- The hypotheses on the bound variable contradict each other, so the step holds vacuously.
-- The hypotheses on the bound variable contradict each other, so the step holds vacuously.
-- H2 := ∀ d : ℕ, 300 < d → d < 10 →     ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,       ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)

theorem OMA.solution : OMA.R_oeis_a375575_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a375575_R1_H2_R1.H2
  intros
  exfalso
  omega

