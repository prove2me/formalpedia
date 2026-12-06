-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceStrictBelowAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:41:54.461785+00:00
-- url     : https://prove2.me/submissions/17771c46-86b7-41ab-b68a-25671d755eef

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- The actual strict McKean lower-passage rule is admissible for the
completed right-continuous natural filtration, including null bad paths. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F) (x a : ℝ) :
    Kyprianou.Ch09.B1.AdmissibleStop F
      (Kyprianou.Ch09.B1.firstStrictBelow (fun t ω => x + X t ω) a) := by
  let Y := fun (t : ℝ≥0) (ω : Ω) => -(x + X t ω)
  haveI : F.IsRightContinuous := ⟨fun t => by
    rw [F.rightCont_eq_of_neBot_nhdsGT]
    exact (hX.2.2 t).symm.le⟩
  have hPast (s t : ℝ≥0) (hst : s ≤ t) : Measurable[F t] (Y s) := by
    have hx : Measurable[F t] (X s) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)
    exact (measurable_const.add hx).neg
  have hNull (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    rw [hX.2.1 t]
    apply MeasurableSpace.measurableSet_sup.mpr
    exact .basic A (Or.inr (MeasurableSpace.measurableSet_generateFrom
      ⟨toMeasurable P A, measurableSet_toMeasurable _ _,
        (measure_toMeasurable (μ := P) A).trans hA, subset_toMeasurable _ _⟩))
  have hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t := by
    filter_upwards [hX.1.cadlag_ae] with ω hω
    exact fun t => (continuousWithinAt_const.add (hω t).1).neg
  have hStop := Kyprianou.Ch08.StageB.strictPassageStoppingTimeWithPastNullSetsV1
    P F Y (-a) hPast hNull hR
  have hEq : Kyprianou.Ch08.tauPlus Y (-a) =
      Kyprianou.Ch09.B1.firstStrictBelow (fun t ω => x + X t ω) a := by
    funext ω
    unfold Kyprianou.Ch08.tauPlus Kyprianou.Ch09.B1.firstStrictBelow
    congr 1
    ext t
    constructor
    · rintro ⟨u, hu, hut, hxu⟩
      exact ⟨u, hu, neg_lt_neg_iff.mp hxu, hut.symm⟩
    · rintro ⟨u, hu, hxu, htu⟩
      exact ⟨u, hu, htu.symm, neg_lt_neg hxu⟩
  rw [hEq] at hStop
  exact hStop
