-- Prove2me | solution 1 for CVQKD.Energy.recordAcceptanceWeight_ball
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:49.438877+00:00
-- url     : https://prove2.me/submissions/6ccff920-d5b3-497f-9f43-0522de0c0cea

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Specialization to the unchanged honest records X and Y. The established
real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume
identities. The output is exactly the existing acceptedDensity. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) {A : Set (Records n)} {R : ℝ}
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R) :
    AcceptanceBallBound (ABModes n) R (recordAcceptanceWeight n A) := by
  intro α
  let z := (recordAmplitudeMeasurableEquiv n).symm α
  have hz : recordAmplitude n z.1 z.2 = α := (recordAmplitudeMeasurableEquiv n).apply_symm_apply α
  change 0 ≤ A.indicator (fun _ => (1 : ℝ)) z ∧
    A.indicator (fun _ => (1 : ℝ)) z ≤ _
  by_cases h : z ∈ A
  · have hα : α ∈ amplitudeBall (ABModes n) R := by
      change ‖α‖ ^ 2 ≤ R
      rw [← hz, recordAmplitude_norm_sq]
      exact hB z h
    simp only [Set.indicator_of_mem h, Set.indicator_of_mem hα, zero_le_one, le_refl, and_self]
  · simp only [Set.indicator_of_notMem h, le_refl, true_and]
    by_cases hα : α ∈ amplitudeBall (ABModes n) R <;> simp [hα]
