-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.mem_cutSet_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:59:23.172538+00:00
-- url     : https://prove2.me/submissions/29177c7d-e35e-499d-9df7-899e912abecb

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_d0.hex_1f.Thm_GlobalTheory_TrueGeo_CutModel_valAt_eq_zero_iff
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_TrueGeo_CutModel_exists_genAt
import Theorems.hex_a7.hex_07.Thm_GlobalTheory_TrueGeo_CutModel_mem_cutSet_iff
import Theorems.hex_bc.hex_d5.Thm_GlobalTheory_TrueGeo_CutModel_genAt_crd
import Theorems.hex_ab.hex_d7.Thm_GlobalTheory_TrueGeo_CutModel_sum_unitCoef
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution (y : GeomPt (proj F N) E) :
    y ∈ cutSet (proj F N) E (crd F N) (unitCoef E N) ↔
      ∀ i : Fin N, (proj F N).ι (below y.1) ∉ chart F N i.succ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), GenAt (proj F N) (crd F N) (below y.1) k :=
    exists_genAt _ _ ((proj F N).bpf_hyp (proj_gen_mem F N 0)) (below y.1)
  refine (mem_cutSet_iff _ E _ _ y hk).trans (forall_congr' fun i : Fin N => ?_)
  rw [sum_unitCoef F E N i fun l => valAt y.1 (crd F N l / crd F N k), valAt_eq_zero_iff _ (hk.2 _),
    ← genAt_crd]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : crd F N (Fin.succ i) ≠ 0 := fun e => h.ne_zero (by rw [e, zero_div])
    refine ⟨h0, fun l => ?_⟩
    have := (hk.2 l).mul h.inv.regAt
    rwa [inv_div, div_mul_div_cancel₀ hk.1] at this
  · obtain ⟨a, ha⟩ := hk.2 (Fin.succ i)
    obtain ⟨b, hb⟩ := h.2 k
    refine ⟨a, IsUnit.of_mul_eq_one b (IsFractionRing.injective _ (proj F N).Fn ?_), ha⟩
    rw [map_mul, ha, hb, map_one, div_mul_div_cancel₀ hk.1, div_self h.1]
end GlobalTheory.TrueGeo.CutModel
