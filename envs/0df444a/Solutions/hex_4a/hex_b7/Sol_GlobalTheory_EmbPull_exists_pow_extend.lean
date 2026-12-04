-- Prove2me | solution 1 for GlobalTheory.EmbPull.exists_pow_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:51:14.561178+00:00
-- url     : https://prove2.me/submissions/93623d7d-621e-4148-8c1d-6777b4f5c12a

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Theorems.hex_0e.hex_5d.Thm_GlobalTheory_EmbPull_gs_pullTo
import Theorems.hex_11.hex_65.Thm_GlobalTheory_EmbPull_mem_wchart_of_eq
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_restrict
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_LBGerm_mem_secOn_of_germ
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_MulFinite_gs_pow
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_f9.hex_fb.Thm_GlobalTheory_PushInv_gm_comp
import Theorems.hex_19.hex_22.Thm_GlobalTheory_PushInv_stalk_inj
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_91.hex_95.Thm_GlobalTheory_SegreCoord_gs_stalkMap
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbPull
open ReciprocityTheory.ChartRestriction.G.Out VVRank TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
namespace GlobalTheory.EmbPull
theorem _root_.solution [CompactSpace Y] [QuasiSeparatedSpace Y] (hL : L.IsLB) {φ : K → (Y ⟶ X)}
    {φ' : K → (Y' ⟶ X)} {ε : K → ℤ} (h : Y' ⟶ Y) [IsOpenImmersion h] (e : ∀ k, h ≫ φ k = φ' k) (a : Γ(Y, ⊤))
    (ha : h.opensRange = Y.basicOpen a) (x : (LB.LinComb L φ' ε).Sec) :
    ∃ (n : ℕ) (u : (LB.LinComb L φ ε).Sec), ∀ j z, z ∈ LB.wchart L φ' j →
      gs (𝟙 _) z (LB.wchart L φ' j) ((pullTo u h e).f j) = gs h z ⊤ a ^ n * gs (𝟙 _) z (LB.wchart L φ' j) (x.f j) := by
  have hz : ∀ z, h z ∈ Y.basicOpen a := fun z => ha.le ⟨z, rfl⟩
  choose θ hθ using fun j => PushInv.exists_lift h (Y.basicOpen a ⊓ (LB.LinComb L φ ε).U j)
    (inf_le_left.trans ha.ge) (LB.wchart L φ' j) (fun z hz => mem_wchart_of_eq h e z j hz.2) (x.f j)
  have hθ' : θ ∈ secOn (LB.LinComb L φ ε) (Y.basicOpen a) := LBGerm.mem_secOn_of_germ θ fun g i j hg hi hj => by
    obtain ⟨z, rfl⟩ := ha.ge hg
    apply PushInv.stalk_inj h z
    have hi' := mem_wchart_of_eq h e z i hi
    have hj' := mem_wchart_of_eq h e z j hj
    rw [map_mul, ← gs_stalkMap _ z (Y.basicOpen a ⊓ (LB.LinComb L φ ε).U i) ⟨hg, hi⟩,
      ← gs_stalkMap _ z (Y.basicOpen a ⊓ (LB.LinComb L φ ε).U j) ⟨hg, hj⟩,
      ← PushInv.gm_comp _ (𝟙 _) z ((LB.LinComb L φ ε).U i ⊓ (LB.LinComb L φ ε).U j) ⟨hi, hj⟩, Category.comp_id]
    have e₁ := hθ i _ (𝟙 _) z ⟨hg, hi⟩
    have e₂ := hθ j _ (𝟙 _) z ⟨hg, hj⟩
    rw [Category.id_comp] at e₁ e₂
    rw [e₁, e₂]
    refine (sec_trans x (𝟙 _) z hi' hj').trans (congrArg (fun q : (Y'.presheaf.stalk z)ˣ => q.val * _) ?_)
    refine Eq.trans ?_ (gm_linComb L φ ε h z i j hi hj).symm
    simp only [trF, e, Category.id_comp]
  obtain ⟨n, t, ht⟩ := AbLaw.SecOn.exists_pow_smul_eq_restrict (LB.isLB_linComb hL φ ε) (V := ⊤) isCompact_univ
    isQuasiSeparated_univ a le_top rfl ((AbLaw.SecOn.equivFamilies _ _).symm ⟨θ, hθ'⟩)
  refine ⟨n, AbLaw.SecOn.topEquiv _ t, fun j z hj => ?_⟩
  have hj' : h z ∈ (LB.LinComb L φ ε).U j := wchart_le_of_eq h e j hj
  have hm : h z ∈ Y.basicOpen a ⊓ (LB.LinComb L φ ε).U j := ⟨hz z, hj'⟩
  have q := congrArg (fun s => gs h z _ (GlobalTheory.LB.coord s j)) ht
  have e₁ := hθ j _ (𝟙 _) z hm
  rw [Category.id_comp] at e₁
  rw [gs_pullTo _ _ _ _ _ _ hj, Category.id_comp, ← e₁]
  refine (gs_res h z _ hj' _).trans ((gs_res h z _ hm _).symm.trans (q.symm.trans ((gs_mul h z _ hm _ _).trans
    (congrArg₂ (· * ·) ?_ rfl))))
  exact (gs_res h z _ hm _).trans ((LBGerm.gs_pow h z _ (hz z) _ _).trans (congrArg (· ^ n) (gs_res h z _ (hz z) _)))
end GlobalTheory.EmbPull
