-- Prove2me | solution 1 for GlobalTheory.T.ddc_eq_of_local_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:29:33.129088+00:00
-- url     : https://prove2.me/submissions/0569da94-2568-42ef-a62f-ea3c5636d4b7

import Mathlib
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEqStatement
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_67.hex_85.Thm_GlobalTheory_SecForm_DdcGerm_ddc_eq_of_eventuallyEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (α : A.Fld) (x : A.Pt) (f : V n → Alt n), A.loc α x.1.1 =ᶠ[𝓝 x.crd] f → A.ddc α x = kappa • delAt (dbarAt f) x.crd := by
  first | exact @GlobalTheory.SecForm.DdcGerm.ddc_eq_of_eventuallyEq | exact GlobalTheory.SecForm.DdcGerm.ddc_eq_of_eventuallyEq | (intros; apply GlobalTheory.SecForm.DdcGerm.ddc_eq_of_eventuallyEq <;> assumption)
end _root_.GlobalTheory.T
