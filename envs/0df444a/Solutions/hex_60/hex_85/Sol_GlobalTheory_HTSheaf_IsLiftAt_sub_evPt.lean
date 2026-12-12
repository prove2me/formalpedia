-- Prove2me | solution 1 for GlobalTheory.HTSheaf.IsLiftAt.sub_evPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:11:18.500213+00:00
-- url     : https://prove2.me/submissions/5a31c512-f748-41a2-9998-5950b83b3ff7

import Mathlib
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Theorems.hex_03.hex_c5.Thm_GlobalTheory_HTSheaf_exists_affine_le
import Theorems.hex_a8.hex_8c.Thm_GlobalTheory_HTSheaf_evPt_mem
import Theorems.hex_d6.hex_94.Thm_GlobalTheory_HTSheaf_evPt_resM
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_PtNorm_isLocalRing_intO
import Theorems.hex_71.hex_77.Thm_GlobalTheory_PtNorm_top_le_preimage_iff
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_Retract_exists_affine_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_SectionsProduct_exists_affine_le
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d8.hex_93.Thm_P2M_GlobalTheory_HTSheaf___app_eq_zero_iff_4f3e360cf151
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct NNReal CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTLat GlobalTheory.LocM GlobalTheory.ChTor
open GlobalTheory.PtNorm (evz top_le_preimage_iff isLocalRing_intO)
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTSheaf
variable {p : ℕ} [Fact p.Prime] {C : SCF p} {Λ : Type} [CommRing Λ] [StarRing Λ]
  {P : Point p (fldVal C) ↥(intO ↥C.S) Λ} {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Sp ↥(intO ↥C.S) ⟶ X}
  {φ : P.G.left ⟶ G.left} (hφ : IsGrpPullback P.G G z φ) {U V : X.Opens}
variable {hφ} {N : ℕ} {u u' : Γ(modN (omega G) N, ⊤)} {v v' : P.OmC}
variable [QuasiSeparated G.hom]
namespace GlobalTheory.HTSheaf
namespace IsLiftAt
theorem _root_.solution (h : IsLiftAt hφ u v) (e : ⊤ ≤ z ⁻¹ᵁ U) {s : Γ(omega G, U)}
    (hs : (cokernel.π (N • 𝟙 (omega G))).app U s = resM _ le_top u) : ∃ w ∈ P.latOm, v - evPt hφ e s = N • w := by
  have := isLocalRing_intO ↥C.S
  obtain ⟨U', e', s', hs', w, hw, h⟩ := h
  obtain ⟨W, hW, k, hle⟩ := exists_affine_le (U := U' ⊓ U) (le_inf e' e)
  obtain ⟨r, hr⟩ := (π_app_eq_zero_iff hW N (resM _ (hle.trans inf_le_left) s' - resM _ (hle.trans inf_le_right) s)).1 (by
    rw [map_sub, app_resM, app_resM, hs, hs', resM_resM, resM_resM, sub_self])
  have := congrArg (evPt hφ k) hr
  rw [map_nsmul, map_sub, evPt_resM, evPt_resM] at this
  exact ⟨w + evPt hφ k r, add_mem hw (evPt_mem hφ k r), by rw [smul_add, ← h, this, sub_add_sub_cancel]⟩
end IsLiftAt
end GlobalTheory.HTSheaf
