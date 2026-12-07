-- Prove2me | solution 1 for GlobalTheory.SecForm.DdcGerm.ddc_eq_of_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:27:10.884685+00:00
-- url     : https://prove2.me/submissions/b7d9ec82-d1f5-4553-800e-74d7848d9322

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Theorems.hex_19.hex_b7.Thm_GlobalTheory_SecForm_DdcGerm_delAt_germ
import Theorems.hex_70.hex_86.Thm_GlobalTheory_SecForm_DdcGerm_dbarAt_germ
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_SecForm_DdcGerm_loc_dbar_of_mem
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcGerm
namespace GlobalTheory.SecForm.DdcGerm
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (α : A.Fld) (x : A.Pt)
    (f : V n → Alt n), A.loc α x.1.1 =ᶠ[𝓝 x.crd] f → A.ddc α x = kappa • delAt (dbarAt f) x.crd := by
  intro M _ n A α x f h
  have ht : (A.e x.1.1).target ∈ 𝓝 x.crd := (A.e x.1.1).open_target.mem_nhds ((A.e x.1.1).map_source x.2)
  have key : A.loc (A.dbar α) x.1.1 =ᶠ[𝓝 x.crd] dbarAt f := by
    filter_upwards [ht, h.eventuallyEq_nhds] with v hv hv'
    rw [loc_dbar_of_mem A α _ hv, dbarAt_germ hv']
  change kappa • delAt (A.loc (A.dbar α) x.1.1) x.crd = _
  rw [delAt_germ key]
end GlobalTheory.SecForm.DdcGerm
