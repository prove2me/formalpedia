-- Prove2me | solution 1 for GlobalTheory.BcUnique.loc_ddc_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:30:13.182053+00:00
-- url     : https://prove2.me/submissions/715d6b56-1e00-4912-968c-be9641c75414

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_93.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqOfLocalEq
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphere
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_05.hex_d6.Thm_GlobalTheory_CxForm_delAt_dbarAt_fun
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_67.hex_85.Thm_GlobalTheory_SecForm_DdcGerm_ddc_eq_of_eventuallyEq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique
namespace GlobalTheory.BcUnique
theorem _root_.solution {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (g : M → ℝ) (i : A.ι) {x : V n}
    (hx : x ∈ (A.e i).target) {u : V n → ℝ} (hu : ContDiffAt ℝ 2 u x) (h : ∀ v, g ((A.e i).symm v) = u v) :
    A.loc (A.ddc (A.fn g)) i x = ofValues (ddc u x) := by
  rw [HolAtlas.loc, dif_pos hx, ← delAt_dbarAt_fun hu]
  have e : (A.e i) ((A.e i).symm x) = x := (A.e i).right_inv hx
  refine (GlobalTheory.SecForm.DdcGerm.ddc_eq_of_eventuallyEq A _ _ (fun x => algebraMap ℂ (Alt n) (u x)) ?_).trans ?_
  · change A.loc (A.fn g) i =ᶠ[𝓝 ((A.e i) ((A.e i).symm x))] _
    rw [e]
    filter_upwards [(A.e i).open_target.mem_nhds hx] with w hw
    rw [HolAtlas.loc, dif_pos hw, ← h w]
    rfl
  · change kappa • delAt _ ((A.e i) ((A.e i).symm x)) = _
    rw [e]
end GlobalTheory.BcUnique
