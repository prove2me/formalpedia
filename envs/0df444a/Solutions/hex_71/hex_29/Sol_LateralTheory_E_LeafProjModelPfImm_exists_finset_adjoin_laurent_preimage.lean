-- Prove2me | solution 1 for LateralTheory.E.LeafProjModelPfImm.exists_finset_adjoin_laurent_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:57:51.633628+00:00
-- url     : https://prove2.me/submissions/ffb833b2-427c-4c91-990a-a9060d3de27c

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
import Theorems.hex_18.hex_8e.Thm_LateralTheory_E_LeafProjModelPfImm_fnOn_top_eq_base
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm
namespace LateralTheory.E.LeafProjModelPfImm
theorem _root_.solution {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] A) (hf : Function.Surjective f) (v : Fin (n + 1) → A) (hv0 : v 0 = 1)
    (hvs : ∀ j, v j.succ = f (X j)) (hv : Ideal.span (Set.range v) = ⊤) (W : (Sp A).Opens) (hW : W = ⊤)
    (h : W ≤ pt (algebraMap k A) v hv ⁻¹ᵁ chart k n 0) :
    Function.Surjective (eval₂Hom (baseRingHom (pt (algebraMap k A) v hv ≫ PSpace.str k n) W).hom
      (pullRatio (pt (algebraMap k A) v hv) W 0 h)) := by
  subst hW
  have hr : ∀ j, pullRatio (pt (algebraMap k A) v hv) ⊤ 0 h j = fnOn ⊤ (v j) := fun j => by
    have := pullRatio_pt_mul (algebraMap k A) v hv 0 j h
    rwa [hv0, map_one, mul_one] at this
  intro g
  obtain ⟨a, rfl⟩ := fnOn_top_bijective.2 g
  obtain ⟨p, rfl⟩ := hf a
  refine ⟨rename Fin.succ p, ?_⟩
  rw [coe_eval₂Hom, eval₂_rename, pt_str]
  have hfx : f = aeval (fun j => f (X j)) := algHom_ext fun j => by simp
  conv_rhs => rw [hfx, aeval_def, MvPolynomial.hom_eval₂ ]
  congr 1
  · ext r; exact fnOn_top_eq_base _ r
  · funext j; simp [Function.comp, hr, hvs]
end LateralTheory.E.LeafProjModelPfImm
