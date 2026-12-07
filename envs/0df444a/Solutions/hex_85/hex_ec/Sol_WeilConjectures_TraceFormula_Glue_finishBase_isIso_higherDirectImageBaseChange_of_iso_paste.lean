-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_isIso_higherDirectImageBaseChange_of_iso_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:12:39.639489+00:00
-- url     : https://prove2.me/submissions/3483aeb9-e924-4ee3-b677-ba9e7cdde526

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_0d.hex_0e.Thm_AlgebraicGeometry_exists_frobenius_over_zmodp
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_fd.hex_9e.Thm_AlgebraicGeometry_exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one
import Theorems.hex_5e.hex_6b.Thm_AlgebraicGeometry_exists_section_comp_eq_of_smooth_of_henselianLocalRing
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing
import Theorems.hex_11.hex_18.Thm_AlgebraicGeometry_geometricallyConnected_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected_pullback_snd
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_7c.hex_dc.Thm_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_49.hex_44.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_2d.hex_a5.Thm_AlgebraicGeometry_isOpenImmersion_of_etale_of_universallyInjective
import Theorems.hex_77.hex_46.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field
import Theorems.hex_62.hex_ae.Thm_FamousTheorems_four_lemma_7b
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_6e.hex_1a.Thm_WeilConjectures_Etale_ProperBaseChange_bijective_res_phiY_of_isIso
import Theorems.hex_0b.hex_be.Thm_WeilConjectures_Etale_ProperBaseChange_isIso_of_bijective_res_phiY
import Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Etale_ProperBaseChange_rho_comp
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section ResComp

variable {X Y Z : Scheme.{0}} (a : Z ⟶ Y) (b : Y ⟶ X) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (q : ℕ)

lemma _root_.WeilConjectures.TraceFormula.Finiteness.res_comp_fun :
    ⇑(WeilConjectures.Etale.GabberAffine.res a ((FiniteFields.Etale.smallEtalePullback b).obj F) q) ∘ ⇑(WeilConjectures.Etale.GabberAffine.res b F q) =
      (fun z ↦ z.comp (Ext.mk₀ ((FiniteFields.Etale.smallEtalePullbackComp a b).app F).hom) (add_zero q)) ∘
        ⇑(WeilConjectures.Etale.GabberAffine.res (a ≫ b) F q) :=
  funext (WeilConjectures.HigherDirectImage.Res.res_comp a b F q)

lemma _root_.WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_left
    (ha : Function.Bijective (WeilConjectures.Etale.GabberAffine.res a ((FiniteFields.Etale.smallEtalePullback b).obj F) q)) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res b F q) ↔
      Function.Bijective (WeilConjectures.Etale.GabberAffine.res (a ≫ b) F q) := by
  rw [← Function.Bijective.of_comp_iff' ha, WeilConjectures.TraceFormula.Finiteness.res_comp_fun,
    Function.Bijective.of_comp_iff' (WeilConjectures.Etale.CohPb.ext_postcomp_bijective _ q)]

end ResComp

section Geom

end Geom

section Iso


end Iso

end WeilConjectures.TraceFormula.Finiteness

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb

set_option backward.isDefEq.respectTransparency.types false

section Comp

variable {X₀ X₁ X₂ : Scheme.{0}} (a : X₂ ⟶ X₁) (b : X₁ ⟶ X₀) {Ω : Type} [Field Ω]
  [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X₂)


lemma _root_.WeilConjectures.Etale.ProperBaseChange.psi_comp : WeilConjectures.Etale.ShStalk.psi a t ≫ WeilConjectures.Etale.ShStalk.psi b (t ≫ a) = WeilConjectures.Etale.ShStalk.psi (a ≫ b) t := by
  rw [WeilConjectures.Etale.ShStalk.psi, WeilConjectures.Etale.ShStalk.psi, WeilConjectures.Etale.ShStalk.psi, ← Spec.map_comp]
  exact congrArg (fun r ↦ Spec.map r) (WeilConjectures.Etale.ProperBaseChange.rho_comp a b t)

end Comp

section Paste

variable {X X₁ X₂ Y Y₁ Y₂ : Scheme.{0}} {f : Y ⟶ X} {g₁ : X₁ ⟶ X} {f₁ : Y₁ ⟶ X₁} {g₁' : Y₁ ⟶ Y}
  (h₁ : IsPullback g₁' f₁ f g₁) {g₂ : X₂ ⟶ X₁} {f₂ : Y₂ ⟶ X₂} {g₂' : Y₂ ⟶ Y₁}
  (h₂ : IsPullback g₂' f₂ f₁ g₂) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f₁]
  [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ X₂)


lemma _root_.WeilConjectures.Etale.ProperBaseChange.phiY_paste : WeilConjectures.Etale.ShStalk.phiY h₂ t ≫ WeilConjectures.Etale.ShStalk.phiY h₁ (t ≫ g₂) = WeilConjectures.Etale.ShStalk.phiY (h₂.paste_horiz h₁) t := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (WeilConjectures.Etale.ShStalk.phiY h₂ t ≫ ·) (WeilConjectures.Etale.ShStalk.phiY_psh h₁ (t ≫ g₂))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₁') (WeilConjectures.Etale.ShStalk.phiY_psh h₂ t)).trans
        ((Category.assoc _ _ _).trans (WeilConjectures.Etale.ShStalk.phiY_psh (h₂.paste_horiz h₁) t).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (WeilConjectures.Etale.ShStalk.phiY h₂ t ≫ ·) (WeilConjectures.Etale.ShStalk.phiY_snd h₁ (t ≫ g₂))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ WeilConjectures.Etale.ShStalk.psi g₁ (t ≫ g₂)) (WeilConjectures.Etale.ShStalk.phiY_snd h₂ t)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (pullback.snd f₂ (WeilConjectures.Etale.ShStalk.tc t) ≫ ·) (WeilConjectures.Etale.ProperBaseChange.psi_comp g₂ g₁ t)).trans
              (WeilConjectures.Etale.ShStalk.phiY_snd (h₂.paste_horiz h₁) t).symm)))))

end Paste

section Converse

end Converse

end WeilConjectures.Etale.ProperBaseChange

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

open WeilConjectures.Etale

open WeilConjectures.Etale.ShStalk

open WeilConjectures.Etale.ProperBaseChange

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

theorem _root_.solution
    {B A B₁ A₁ B₂ A₂ : Scheme.{0}}
    {f : A ⟶ B} {g₁ : B₁ ⟶ B} {f₁ : A₁ ⟶ B₁} {g₁' : A₁ ⟶ A}
    (h : IsPullback g₁' f₁ f g₁)
    (eB : B₂ ≅ B₁) (eA : A₂ ≅ A₁) {f₂ : A₂ ⟶ B₂}
    (hcomm : eA.hom ≫ f₁ = f₂ ≫ eB.hom)
    [QuasiCompact f] [QuasiSeparated f]
    (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf A)
    (hpasted : IsIso (WeilConjectures.Etale.higherDirectImageBaseChange
      ((IsPullback.of_horiz_isIso ⟨hcomm⟩).paste_horiz h) q G)) :
    IsIso (WeilConjectures.Etale.higherDirectImageBaseChange h q G) := by
  let hIso : IsPullback eA.hom f₂ f₁ eB.hom :=
    IsPullback.of_horiz_isIso ⟨hcomm⟩
  letI : QuasiCompact f₁ := MorphismProperty.of_isPullback h inferInstance
  letI : QuasiSeparated f₁ := MorphismProperty.of_isPullback h inferInstance
  letI : QuasiCompact f₂ := MorphismProperty.of_isPullback hIso inferInstance
  letI : QuasiSeparated f₂ := MorphismProperty.of_isPullback hIso inferInstance
  letI : IsIso (WeilConjectures.Etale.higherDirectImageBaseChange (hIso.paste_horiz h) q G) := hpasted
  refine WeilConjectures.Etale.ProperBaseChange.isIso_of_bijective_res_phiY h q G fun Ω _ _ s ↦ ?_
  let t : Spec (.of Ω) ⟶ B₂ := s ≫ eB.inv
  have ht : t ≫ eB.hom = s := by simp [t, Category.assoc]
  have hp := WeilConjectures.Etale.ProperBaseChange.bijective_res_phiY_of_isIso (hIso.paste_horiz h) q G t
  haveI : AlgebraicGeometry.Etale eB.hom := inferInstance
  haveI : IsIso (WeilConjectures.Etale.ShStalk.phiY hIso t) := WeilConjectures.Etale.ShStalk.isIso_phiY hIso t
  -- Use the left-associated point from the outset. This is exactly the
  -- coefficient expected by bijective_res_iff_comp_left; no transport of
  -- a separately constructed restriction-bijectivity proposition is needed.
  have hrestrict : Function.Bijective
      (WeilConjectures.Etale.GabberAffine.res (WeilConjectures.Etale.ShStalk.phiY hIso t)
        ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.phiY h (t ≫ eB.hom))).obj
          ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.psh ((t ≫ eB.hom) ≫ g₁) f)).obj G)) q) :=
    WeilConjectures.Etale.P1BaseChange.bijective_res_of_isIso _ _ _
  have hcomp : Function.Bijective
      (WeilConjectures.Etale.GabberAffine.res (WeilConjectures.Etale.ShStalk.phiY h (t ≫ eB.hom))
        ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.psh ((t ≫ eB.hom) ≫ g₁) f)).obj G) q) := by
    apply (WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_left
      (WeilConjectures.Etale.ShStalk.phiY hIso t) (WeilConjectures.Etale.ShStalk.phiY h (t ≫ eB.hom))
      ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.psh ((t ≫ eB.hom) ≫ g₁) f)).obj G) q hrestrict).2
    -- Package the point and its dependent arrow together. Sigma.ext
    -- transports the whole family, instead of rewriting an arrow inside a
    -- proposition whose sheaf and Ext carrier depend on its codomain.
    let Q : (Σ z : (Spec (.of Ω) ⟶ B), WeilConjectures.Etale.ShStalk.Ysh t f₂ ⟶ WeilConjectures.Etale.ShStalk.Ysh z f) → Prop :=
      fun v ↦ Function.Bijective
        (WeilConjectures.Etale.GabberAffine.res v.2 ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.psh v.1 f)).obj G) q)
    let lhs : Σ z : (Spec (.of Ω) ⟶ B), WeilConjectures.Etale.ShStalk.Ysh t f₂ ⟶ WeilConjectures.Etale.ShStalk.Ysh z f :=
      ⟨(t ≫ eB.hom) ≫ g₁, WeilConjectures.Etale.ShStalk.phiY hIso t ≫ WeilConjectures.Etale.ShStalk.phiY h (t ≫ eB.hom)⟩
    let rhs : Σ z : (Spec (.of Ω) ⟶ B), WeilConjectures.Etale.ShStalk.Ysh t f₂ ⟶ WeilConjectures.Etale.ShStalk.Ysh z f :=
      ⟨t ≫ (eB.hom ≫ g₁), WeilConjectures.Etale.ShStalk.phiY (hIso.paste_horiz h) t⟩
    have he : lhs = rhs := by
      apply Sigma.ext (Category.assoc t eB.hom g₁)
      exact heq_of_eq (WeilConjectures.Etale.ProperBaseChange.phiY_paste h hIso t)
    have hrhs : Q rhs := hp
    have hlhs : Q lhs := (congrArg Q he).mpr hrhs
    exact hlhs
  -- Again rewrite the entire dependent proposition, rather than using
  -- simpa-using on separately elaborated pullback/sheaf types.
  first
  | rw [ht] at hcomp; exact hcomp
  | simp only [ht] at hcomp; exact hcomp

end WeilConjectures.TraceFormula.Glue

end

end
