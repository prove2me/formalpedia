-- Prove2me | solution 1 for GlobalTheory.T.smooth_continuous_limsup_ext_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:45.554673+00:00
-- url     : https://prove2.me/submissions/0d30f2ad-0eb9-4845-a437-c9e34e9bd964

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEq
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEqStatement
import Theorems.hex_2c.hex_40.Thm_GlobalTheory_Div_SmoothLimsup_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (S : Set Y) (u : Y → ℝ), IsOpen S → A.SmoothOn S u → ContinuousOn u S ∧ ∀ y ∈ S, GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u y = u y := by
  first | exact @GlobalTheory.Div.SmoothLimsup.main | exact GlobalTheory.Div.SmoothLimsup.main | (intros; apply GlobalTheory.Div.SmoothLimsup.main <;> assumption)
end _root_.GlobalTheory.T
