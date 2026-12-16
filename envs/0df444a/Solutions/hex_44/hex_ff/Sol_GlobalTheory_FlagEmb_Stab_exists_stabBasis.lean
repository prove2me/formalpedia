-- Prove2me | solution 1 for GlobalTheory.FlagEmb.Stab.exists_stabBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:24:14.607488+00:00
-- url     : https://prove2.me/submissions/2a5dca3d-ff27-428c-876f-6d0b7d1a3d49

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_da.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasis
import Theorems.hex_13.hex_d3.Thm_GlobalTheory_FlagEmb_Stab_basis_of_lieBasis
import Theorems.hex_66.hex_48.Thm_GlobalTheory_FlagEmb_Stab_dualMapR_eq
import Theorems.hex_7b.hex_d1.Thm_GlobalTheory_FlagEmb_Stab_spMap_dualMapR_id
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f7.hex_3b.Thm_GlobalTheory_ModelChart_spMap_dualMapR_id
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5d.hex_dc.Thm_GlobalTheory_exists_affine_lieBasis_baseChange
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FlagEmb
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.Stab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X0 : Scheme.{0}}
  (t : SAB H X0) {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
namespace GlobalTheory.FlagEmb.Stab
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (X : Scheme.{0}) [IsLocallyNoetherian X] (t : SAB H X) (x : X) :
    ∃ (U : X.affineOpens) (n : ℕ) (v : Fin n → Tn t Γ(X, U.1)), x ∈ U.1 ∧ StabBasis t U.2.fromSpec v := by
  have := t.semi.smooth
  obtain ⟨U, hU, hxU, -, n, v₀, hv⟩ := GlobalTheory.exists_affine_lieBasis_baseChange X t.G x ⊤ trivial
  have key : ∀ (R' : Type) [CommRing R'] (φ : Γ(X, U) →+* R'),
      (∀ j, IsTanAtG t (spMap φ ≫ hU.fromSpec) (spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR φ) ≫ v₀ j)) ∧
        ∀ w, IsTanAtG t (spMap φ ≫ hU.fromSpec) w → ∃! a : Fin n → R', IsCombAtG t (spMap φ ≫ hU.fromSpec)
          (fun j => spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR φ) ≫ v₀ j) a w := fun R' _ φ => by
    obtain ⟨v', h1, h2⟩ := hv R' φ _ _ (isGrpPullback_pullback t.G (spMap φ ≫ hU.fromSpec))
    have h := basis_of_lieBasis t (spMap φ ≫ hU.fromSpec) v' h2
    have e : (fun j => (v' j).left ≫ pullback.fst t.G.hom (spMap φ ≫ hU.fromSpec)) =
        fun j => spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR φ) ≫ v₀ j := funext h1
    refine ⟨fun j => h1 j ▸ h.1 j, fun w hw => e ▸ h.2 w hw⟩
  refine ⟨⟨U, hU⟩, n, v₀, hxU, fun j => ?_, fun R' _ φ w hw => ?_⟩
  · have h := (key _ (RingHom.id _)).1 j
    have e : spMap (RingHom.id Γ(X, U)) = 𝟙 _ := Spec.map_id _
    rw [spMap_dualMapR_id, e, Category.id_comp, Category.id_comp] at h
    exact h
  · have h := (key R' φ).2 w hw
    rw [dualMapR_eq] at h
    exact h
end GlobalTheory.FlagEmb.Stab
