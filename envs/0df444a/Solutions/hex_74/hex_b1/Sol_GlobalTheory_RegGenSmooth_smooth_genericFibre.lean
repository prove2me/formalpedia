-- Prove2me | solution 1 for GlobalTheory.RegGenSmooth.smooth_genericFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:03:48.691394+00:00
-- url     : https://prove2.me/submissions/342c75e0-6487-4b14-88ff-94fca1c557c3

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_3f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGenericFibreOfAffineOpens
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Theorems.hex_68.hex_87.Thm_GlobalTheory_RegGenSmooth_smooth_of_regular
import Theorems.hex_27.hex_98.Thm_GlobalTheory_RegGenSmooth_ringKrullDim_chart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_0c.hex_60.Thm_GlobalTheory_GenSpread_isIso_stalkMap_of_flat
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_IsArithVar_charZero_base
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_3a.hex_3a.Thm_GlobalTheory_exists_affine_chart_of_isPullback
import Theorems.hex_90.hex_25.Thm_GlobalTheory_height_add_ringKrullDim_quotient_of_finiteType
import Theorems.hex_ab.hex_fa.Thm_GlobalTheory_smoothOfRelativeDimension_genericFibre_of_affine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
theorem _root_.solution (h : IsArithVar p D) (hr : ∀ x, IsRegularLocalRing (X.presheaf.stalk x)) :
    SmoothOfRelativeDimension D (pullback.snd p (spMap (algebraMap k (FractionRing k)))) := by
  have := h.isDomain
  have := h.charZero_base
  have H := IsPullback.of_hasPullback p (spMap (algebraMap k (FractionRing k)))
  refine smoothOfRelativeDimension_genericFibre_of_affine k X p D fun A _ _ i _ hi => ?_
  have : IsProper p := CommonModel.isProper_of_isProjOver h.isProjOver
  have hft : LocallyOfFiniteType (spMap (algebraMap k A)) := by rw [← hi]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp hft
  refine smooth_of_regular _ _ D fun m hm => ⟨?_, ?_⟩
  · obtain ⟨i₀, _, -⟩ := exists_affine_chart_of_isPullback H i hi
    have : Flat (spMap (algebraMap k (FractionRing k))) :=
      flat_specMap_localization (nonZeroDivisors k) _
    have : IsPreimmersion (spMap (algebraMap k (FractionRing k))) :=
      IsPreimmersion.of_isLocalization (nonZeroDivisors k)
    let y : Spec (.of (FractionRing k ⊗[k] A)) := (⟨m, inferInstance⟩ : PrimeSpectrum _)
    have := GenSpread.isIso_stalkMap_of_flat
      (pullback.fst p (spMap (algebraMap k (FractionRing k)))) (i₀ y)
    have := hr (pullback.fst p (spMap (algebraMap k (FractionRing k))) (i₀ y))
    exact IsRegularLocalRing.of_ringEquiv
      (asIso ((pullback.fst p (spMap (algebraMap k (FractionRing k)))).stalkMap (i₀ y)) ≪≫
        asIso (i₀.stalkMap y) ≪≫ Spec.stalkIso (.of _) y).commRingCatIsoToRingEquiv
  · have : Nontrivial (FractionRing k ⊗[k] A) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top |>
      fun _ => (Ideal.Quotient.mk m).domain_nontrivial
    have : Nontrivial A := by
      by_contra hA
      rw [not_nontrivial_iff_subsingleton] at hA
      exact false_of_nontrivial_of_subsingleton (FractionRing k ⊗[k] A)
    obtain ⟨_, hd⟩ := ringKrullDim_chart h H i hi
    have e := height_add_ringKrullDim_quotient_of_finiteType (FractionRing k) m
    rw [hd, ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm),
      add_zero] at e
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m), e]
end GlobalTheory.RegGenSmooth
