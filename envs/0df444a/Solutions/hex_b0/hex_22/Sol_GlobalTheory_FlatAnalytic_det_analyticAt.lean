-- Prove2me | solution 1 for GlobalTheory.FlatAnalytic.det_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:35.493944+00:00
-- url     : https://prove2.me/submissions/a54e7398-ab54-4aa5-8d9d-cc4e4ba05f86

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatAnalytic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace GlobalTheory.FlatAnalytic
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {F : X → Matrix n n ℝ} {x : X}
    (hF : ∀ i j, AnalyticAt ℝ (fun y => F y i j) x) : AnalyticAt ℝ (fun y => (F y).det) x := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop
end GlobalTheory.FlatAnalytic
