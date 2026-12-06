-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.fixedShiftWholePathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:52:58.123475+00:00
-- url     : https://prove2.me/submissions/0a2acc30-6b94-41b7-85b5-b1e949c48744

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

/-- A fixed-time future increment path has the original whole-path law. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F) (t : ℝ≥0) :
    P.map (fun w s => X (t+s) w - X t w) = P.map (fun w s => X s w) := by
  have hXm (u : ℝ≥0) : Measurable (X u) := by
    have hFu : Measurable[F u] (X u) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 u]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl)
    exact hFu.mono (F.le u) le_rfl
  let τ : Ω → WithTop ℝ≥0 := fun _ => (t : WithTop ℝ≥0)
  let U : Ω → ℝ := fun _ => 0
  let Y : Ω → ℝ≥0 → ℝ := fun w s => X s w
  let Z : Ω → ℝ≥0 → ℝ := fun w s => X (t+s) w - X t w
  have hZ : Measurable Z := measurable_pi_lambda _ fun s => (hXm (t+s)).sub (hXm t)
  have hLev := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
    P X hX.1
  have hSMP := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F X hLev hX.2.1
    τ (isStoppingTime_const F t) (fun _ => t) (fun _ _ => rfl)
    ∅ (fun s => by
      change @MeasurableSet Ω (F s) ((∅ : Set Ω) ∩ {w | τ w ≤ (s : WithTop ℝ≥0)})
      rw [Set.empty_inter]
      exact @MeasurableSet.empty Ω (F s))
  have hJoint : P.map (fun w => (U w,Z w)) = (P.map U).prod (P.map Y) := by
    have htrue : {w | (τ w != ⊤) = true} = Set.univ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact bne_iff_ne.mpr WithTop.coe_ne_top
    rw [htrue, Measure.restrict_univ] at hSMP
    simpa [U, Y, Z] using hSMP
  have h := congrArg (Measure.map Prod.snd) hJoint
  rw [Measure.map_map measurable_snd (measurable_const.prodMk hZ), Measure.map_snd_prod,
    Measure.map_apply measurable_const MeasurableSet.univ, Set.preimage_univ, measure_univ,
    one_smul] at h
  exact h
