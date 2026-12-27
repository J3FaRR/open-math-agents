import OMAReductions.R_Erdos120_erdos_120_R3_H1_R1

-- Step Erdos120.erdos_120.R3.H1.R1.H1: hypothesis H1 of reduction Erdos120.erdos_120.R3.H1.R1
-- Credit: @J3FaRR
-- H1 := ∀ U : ℕ → Set ℝ, ((∀ m, IsOpen (U m))) → ((∑' m, volume (U m)) < 1) → (MeasurableSet (Icc (0 : ℝ) 1 \ ⋃ m, U m))

open MeasureTheory Set

/-- `[0,1]` is closed and a countable union of open sets is open, so the
difference is Borel measurable; the measure hypothesis is not needed. -/
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3_H1_R1.H1 := by
  intro U hU _
  exact measurableSet_Icc.diff (MeasurableSet.iUnion fun m => (hU m).measurableSet)
