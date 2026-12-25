import OMAReductions.R_oeis_a087942_R1_H2_R1_H1_R1

-- Step oeis-a087942.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a087942.R1.H2.R1.H1.R1
-- Credit: @J3FaRR
-- The hypotheses m ≤ 300 and 10 ^ 12 ≤ m contradict each other, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a087942_R1_H2_R1_H1_R1.H1
  intros
  exfalso
  omega
