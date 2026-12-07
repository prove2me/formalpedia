-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.nativeGlobalDerivedCohomologyEquiv_pullbackCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:37:00.31583+00:00
-- url     : https://prove2.me/submissions/774053d2-8c3c-4af8-852d-e49809794799

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_94.hex_8e.Def_WeilConjectures_CurveTrace_PerfectGodementExtCohomologySquare
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_0b.hex_ed.Def_WeilConjectures_CurveTrace_PerfectGodementNativeGroupSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_99.hex_b0.Thm_WeilConjectures_CurveTrace_Godement_Normalized_extComparisonMap_native_square
import Theorems.hex_70.hex_ab.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_pullbackCoefficient
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {D : DerivedCategory C} {K L : CochainComplex C ℤ}
  (i : D ≅ DerivedCategory.Q.obj K) (j : D ≅ DerivedCategory.Q.obj L)
  (f : K ⟶ L) [QuasiIso f] (h : i.hom ≫ DerivedCategory.Q.map f = j.hom) (q : ℤ)

include h in
theorem _root_.WeilConjectures.CurveTrace.derivedHomologyComparison :
    ((DerivedCategory.homologyFunctor C q).mapIso i ≪≫
        (DerivedCategory.homologyFunctorFactors C q).app K) ≪≫ isoOfQuasiIsoAt f q =
      (DerivedCategory.homologyFunctor C q).mapIso j ≪≫
        (DerivedCategory.homologyFunctorFactors C q).app L := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, isoOfQuasiIsoAt_hom, Category.assoc]
  rw [← DerivedCategory.homologyFunctorFactors_hom_naturality,
    ← Category.assoc, ← Functor.map_comp, h]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {A B : DerivedCategory C} {K L : CochainComplex C ℤ}
  (i : A ≅ DerivedCategory.Q.obj K) (j : B ≅ DerivedCategory.Q.obj L)
  (d : A ⟶ B) (f : K ⟶ L) (hd : d ≫ j.hom = i.hom ≫ DerivedCategory.Q.map f)

include hd in
theorem _root_.WeilConjectures.CurveTrace.derivedHomologyMap_comparison (q : ℤ) :
    (DerivedCategory.homologyFunctor C q).map d ≫
        ((DerivedCategory.homologyFunctor C q).mapIso j ≪≫
          (DerivedCategory.homologyFunctorFactors C q).app L).hom =
      ((DerivedCategory.homologyFunctor C q).mapIso i ≪≫
          (DerivedCategory.homologyFunctorFactors C q).app K).hom ≫ homologyMap f q := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, ← Functor.map_comp, hd, Functor.map_comp, Category.assoc]
  have hn := (DerivedCategory.homologyFunctorFactors C q).hom.naturality f
  change (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f) ≫
      (DerivedCategory.homologyFunctorFactors C q).hom.app L =
    (DerivedCategory.homologyFunctorFactors C q).hom.app K ≫ homologyMap f q at hn
  rw [hn, Category.assoc]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable (X : Scheme.{0}) (A : FiniteFields.Etale.SmallEtaleAbelianSheaf X)

theorem _root_.WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomology_native_iso (q : ℤ) :
    WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso X A q ≪≫ isoOfQuasiIsoAt (WeilConjectures.CurveTrace.Godement.Normalized.extComparisonMap X A) q =
      (DerivedCategory.homologyFunctor Ab.{1} q).mapIso (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedIso A) ≪≫
        (DerivedCategory.homologyFunctorFactors Ab.{1} q).app (WeilConjectures.CurveTrace.CompactSupportModel.globalComplex A) :=
  WeilConjectures.CurveTrace.derivedHomologyComparison (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X A) (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedIso A)
    (WeilConjectures.CurveTrace.Godement.Normalized.extComparisonMap X A) (WeilConjectures.CurveTrace.Godement.Normalized.extComparisonMap_native_square X A) q

theorem _root_.WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_native (q : ℕ)
    (z : (DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).obj
      (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
        (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus A)))) :
    WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X A q ((WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso X A (q : ℤ)).hom z) =
      WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv A q z := by
  have h := congrArg (fun e => e.hom z) (WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomology_native_iso X A (q : ℤ))
  change (isoOfQuasiIsoAt (WeilConjectures.CurveTrace.Godement.Normalized.extComparisonMap X A) (q : ℤ)).hom
      ((WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso X A (q : ℤ)).hom z) =
    ((DerivedCategory.homologyFunctor Ab.{1} (q : ℤ)).mapIso (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedIso A) ≪≫
      (DerivedCategory.homologyFunctorFactors Ab.{1} (q : ℤ)).app (WeilConjectures.CurveTrace.CompactSupportModel.globalComplex A)).hom z at h
  exact congrArg (WeilConjectures.CurveTrace.CompactSupportModel.globalCohomologyEquiv A q) h

end WeilConjectures.CurveTrace.Godement.Normalized

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) {B : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  (a : (FiniteFields.Etale.smallEtalePullback f).obj A ⟶ B)

set_option maxHeartbeats 600000 in
theorem _root_.solution (q : ℕ)
    (v : (DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).obj
      (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
        (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus A)))) :
    WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv B q
        ((DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).map
          (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f A a) v) =
      Sheaf.H.map a q
        ((Ext.mk₀ (WeilConjectures.Etale.constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
          ((WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv A q v).mapExactFunctor
            (FiniteFields.Etale.smallEtalePullback f)) (zero_add q)) := by
  have hs := WeilConjectures.CurveTrace.derivedHomologyMap_comparison
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y A) (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X B)
    (DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f A a))
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient f A a).hom
    (WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square f A a) (q : ℤ)
  have hv := ConcreteCategory.congr_hom hs v
  change (WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso X B (q : ℤ)).hom
      ((DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).map
        (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f A a) v) =
    HomologicalComplex.homologyMap (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient f A a).hom (q : ℤ)
      ((WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso Y A (q : ℤ)).hom v) at hv
  calc
    _ = WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X B q
        ((WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso X B (q : ℤ)).hom
          ((DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).map
            (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f A a) v)) :=
      (WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_native X B q _).symm
    _ = WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X B q
        (HomologicalComplex.homologyMap (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient f A a).hom (q : ℤ)
          ((WeilConjectures.CurveTrace.Godement.Normalized.nativeSectionsCohomologyIso Y A (q : ℤ)).hom v)) :=
      congrArg (WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv X B q) hv
    _ = _ := by
      rw [WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullbackCoefficient,
        WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_native]

end WeilConjectures.CurveTrace.Godement

end

end
