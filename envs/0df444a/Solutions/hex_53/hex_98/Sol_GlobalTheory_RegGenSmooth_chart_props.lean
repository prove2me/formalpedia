-- Prove2me | solution 1 for GlobalTheory.RegGenSmooth.chart_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:49:03.786201+00:00
-- url     : https://prove2.me/submissions/509a2db1-f4cf-4257-b07b-eb068f120378

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_3f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGenericFibreOfAffineOpens
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Theorems.hex_f8.hex_d0.Thm_GlobalTheory_RegGenSmooth_injective_of_charZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegGenSmooth
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ}
namespace GlobalTheory.RegGenSmooth
theorem _root_.solution (h : IsArithVar p D) {A : Type} [CommRing A] [Algebra k A] (i : Sp A ⟶ X)
    [IsOpenImmersion i] (hi : i ≫ p = spMap (algebraMap k A)) [Nontrivial A] :
    IsDomain A ∧ Algebra.FiniteType k A ∧ FaithfulSMul k A := by
  have := h.isDomain
  have := h.finite
  have := h.isIntegral
  have := h.flat
  have : IsProper p := CommonModel.isProper_of_isProjOver h.isProjOver
  have : IsIntegral (Spec (.of A)) := isIntegral_of_isOpenImmersion i
  have : IsDomain A := (affine_isIntegral_iff (.of A)).1 this
  have hft : LocallyOfFiniteType (spMap (algebraMap k A)) := by rw [← hi]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
  have hfl : Flat (i ≫ p ≫ spMap (Int.castRingHom k)) := inferInstance
  have h₁ := (flat_int_iff_charZero _).1 hfl
  have : CharZero A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.toRingHom.charZero_iff
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.injective |>.1 h₁
  exact ⟨‹_›, RingHom.finiteType_algebraMap.mp hft,
    (faithfulSMul_iff_algebraMap_injective _ _).2 (injective_of_charZero _)⟩
end GlobalTheory.RegGenSmooth
