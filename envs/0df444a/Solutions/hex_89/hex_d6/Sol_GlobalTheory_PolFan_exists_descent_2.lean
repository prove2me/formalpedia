-- Prove2me | solution 2 for GlobalTheory.PolFan.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:20:58.000882+00:00
-- url     : https://prove2.me/submissions/6dbcf201-6fd9-41c2-a0df-d56e1345768b

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
namespace GlobalTheory.PolFan
theorem _root_.solution {X X₁ M F' : Type} [AddCommGroup X] [AddCommGroup X₁] [AddCommGroup M] [iM : Module ℤ M]
    [FunLike F' X X₁] [AddMonoidHomClass F' X X₁] (q : F') (hq : Function.Surjective q) (F : X →ₗ[ℤ] X →ₗ[ℤ] M)
    (hL : ∀ x, q x = 0 → ∀ y, F x y = 0) (hR : ∀ x, q x = 0 → ∀ y, F y x = 0) :
    ∃ F₁ : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] M, ∀ a b, F₁ (q a) (q b) = F a b := by
  have hw : ∀ a a' b b', q a = q a' → q b = q b' → F a b = F a' b' := by
    intro a a' b b' ha hb
    have h1 : q (a - a') = 0 := by rw [map_sub, ha, sub_self]
    have h2 : q (b - b') = 0 := by rw [map_sub, hb, sub_self]
    have e1 := hL _ h1 b
    have e2 := hR _ h2 a'
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e1
    rw [map_sub, sub_eq_zero] at e2
    rw [e1, e2]
  let p := Function.surjInv hq
  have hp : ∀ x, q (p x) = x := Function.surjInv_eq hq
  let f : X₁ → X₁ → M := fun x y => F (p x) (p y)
  have hf : ∀ a b, f (q a) (q b) = F a b := fun a b => hw _ _ _ _ (hp _) (hp _)
  refine ⟨LinearMap.mk₂ ℤ f ?_ ?_ ?_ ?_, fun a b => hf a b⟩
  · intro x x' y
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨a', rfl⟩ := hq x'
    obtain ⟨b, rfl⟩ := hq y
    rw [← map_add, hf, hf, hf, map_add, LinearMap.add_apply]
  · intro c x y
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    rw [← map_zsmul, hf, hf]
    let g : X →+ M := AddMonoidHom.mk' (fun a => F a b) fun a a' => by rw [map_add, LinearMap.add_apply]
    exact (map_zsmul g c a).trans (int_smul_eq_zsmul iM c (F a b)).symm
  · intro x y y'
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    obtain ⟨b', rfl⟩ := hq y'
    rw [← map_add, hf, hf, hf, map_add]
  · intro c x y
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    rw [← map_zsmul, hf, hf]
    let g : X →+ M := AddMonoidHom.mk' (fun b => F a b) fun b b' => map_add (F a) b b'
    exact (map_zsmul g c b).trans (int_smul_eq_zsmul iM c (F a b)).symm
end GlobalTheory.PolFan
