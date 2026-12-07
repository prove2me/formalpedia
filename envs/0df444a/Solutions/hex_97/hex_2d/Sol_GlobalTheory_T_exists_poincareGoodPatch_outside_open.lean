-- Prove2me | solution 1 for GlobalTheory.T.exists_poincareGoodPatch_outside_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:45.735654+00:00
-- url     : https://prove2.me/submissions/92e29cf1-2bd1-4a37-a06c-357113b62262

import Mathlib
import Definitions.hex_87.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPoincareGoodPatchOutsideOpen
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_fc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPoincareGoodPatchOutsideOpenStatement
import Theorems.hex_41.hex_db.Thm_GlobalTheory_GoodTop_exists_goodPatch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {m : ℕ} (E : Fr (ratOf X) (fun _ : Unit => m) 0) (O : X.X.Opens) (H : Mat (fun _ : Unit => m) X.Fn → CxPts X.str σ → Mat (fun _ : Unit => m) ℂ), IsGood E O H → ∀ y ∉ ptsIn X.str σ O, ∃ e S A W c, y ∈ W ∧ GoodPatch E O H e S A W c := by
  first | exact @GlobalTheory.GoodTop.exists_goodPatch | exact GlobalTheory.GoodTop.exists_goodPatch | (intros; apply GlobalTheory.GoodTop.exists_goodPatch <;> assumption)
end _root_.GlobalTheory.T
