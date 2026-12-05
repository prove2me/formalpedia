-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramProgressiveOfRightContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:24:35.859184+00:00
-- url     : https://prove2.me/submissions/f24077a8-e5c9-4296-ab47-1a77c6b4f4a9

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F) :
    IsStronglyProgressive F A.X := by
  apply IsProgressive.isStronglyProgressive
  intro u
  let Xc : ℝ≥0 → Ω → ℝ := fun t w => A.X (min t u) w
  have hm (t : ℝ≥0) : Measurable[F u] (Xc t) := (A.adapted (min t u)).mono (F.mono (min_le_right t u)) le_rfl
  have hr (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun v => Xc v w) (Ici t) t := by
    have hv : ContinuousWithinAt (fun v : ℝ≥0 => min v u) (Ici t) t :=
      (continuous_id.min continuous_const).continuousWithinAt
    exact ContinuousWithinAt.comp (f := fun v : ℝ≥0 => min v u) (g := fun v => A.X v w)
      (A.rightCont w (min t u)) hv (fun v hv' => min_le_min_right u (show t ≤ v from hv'))
  have h := @AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Ω (F u) Xc hm hr
  have hk : Measurable[Subtype.instMeasurableSpace.prod (F u)] (fun p : Set.Iic u × Ω =>
      Xc p.1.1 p.2) :=
    h.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  convert hk using 1
  funext p
  simp [Xc, min_eq_left (show (p.1 : ℝ≥0) ≤ u from p.1.2)]
