-- Prove2me | solution 1 for GlobalTheory.HTSheaf.fibLat_preSub_spanSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:00:44.908108+00:00
-- url     : https://prove2.me/submissions/6a35c2c8-e78e-42aa-a11d-0e067c27dcb9

import Mathlib
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Theorems.hex_03.hex_c5.Thm_GlobalTheory_HTSheaf_exists_affine_le
import Theorems.hex_a8.hex_8c.Thm_GlobalTheory_HTSheaf_evPt_mem
import Theorems.hex_cc.hex_ac.Thm_GlobalTheory_HTSheaf_evPt_smul
import Theorems.hex_d6.hex_94.Thm_GlobalTheory_HTSheaf_evPt_resM
import Theorems.hex_60.hex_85.Thm_GlobalTheory_HTSheaf_IsLiftAt_sub_evPt
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_HTSheaf_exists_eq_of_mem_preSub
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_PtNorm_isLocalRing_intO
import Theorems.hex_71.hex_77.Thm_GlobalTheory_PtNorm_top_le_preimage_iff
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_Retract_exists_affine_le
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_SectionsProduct_exists_affine_le
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
variable (hφ)
namespace GlobalTheory.HTSheaf
theorem _root_.solution {J : Type} [Fintype J] (u : J → Γ(modN (omega G) N, ⊤))
    {L : Submodule ↥(intO ↥C.S) P.OmC} (h₀ : ∀ w ∈ P.latOm, N • w ∈ L) (h₁ : ∀ i, ∃ v ∈ L, IsLiftAt hφ (u i) v) :
    fibLat hφ (preSub (cokernel.π (N • 𝟙 (omega G))) (spanSub u)) ≤ L := by
  have := isLocalRing_intO ↥C.S
  refine Submodule.span_le.2 ?_
  rintro _ ⟨U, e, s, hs, rfl⟩
  obtain ⟨W, hW, k, hle⟩ := exists_affine_le e
  obtain ⟨a, t, r, ht, hr⟩ := exists_eq_of_mem_preSub u hW ((preSub _ _).res_mem hle hs)
  have e₁ := evPt_resM hφ k hle s
  rw [hr, map_add, map_nsmul, map_sum] at e₁
  refine SetLike.mem_coe.2 (e₁ ▸ add_mem (h₀ _ (evPt_mem hφ k r)) (sum_mem fun i _ => ?_))
  obtain ⟨v, hv, h⟩ := h₁ i
  obtain ⟨w, hw, h⟩ := h.sub_evPt k (ht i)
  rw [evPt_smul, ← sub_sub_cancel v (evPt hφ k (t i)), h]
  exact Submodule.smul_mem _ _ (sub_mem hv (h₀ w hw))
end GlobalTheory.HTSheaf
