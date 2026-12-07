-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteHom.globalModuleHomNatIso_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:53:27.853947+00:00
-- url     : https://prove2.me/submissions/1c80e4c4-5b26-489f-904b-f11935610a53

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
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
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.CommSq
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
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.Data.Fintype.Option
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
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_cd.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModuleNaturality
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_56.hex_19.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolutionPullback
import Definitions.hex_50.hex_55.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSectionsActionPullback
import Definitions.hex_77.hex_0e.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSectionsPullback
import Definitions.hex_5a.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteHomTorsion
import Definitions.hex_6a.hex_58.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison
import Definitions.hex_1f.hex_01.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomPullback
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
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
import Theorems.hex_66.hex_88.Thm_WeilConjectures_CurveTrace_FiniteHom_coefficientsActionIso_pullback
import Theorems.hex_f4.hex_f5.Thm_WeilConjectures_CurveTrace_FiniteHom_comparison_transformation_composite_map
import Theorems.hex_e8.hex_53.Thm_WeilConjectures_CurveTrace_FiniteHom_globalModuleHomNatIso_f
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback_f (q : ℕ) :
    (WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback f σ A).f q =
      (WeilConjectures.CurveTrace.Godement.sectionsPullback f).app ((WeilConjectures.CurveTrace.FiniteHom.resolution σ A).X q) ≫
        (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).map ((WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A).f q) := by
  simp [WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback]
  change (WeilConjectures.CurveTrace.Godement.sectionsPullback f).app ((WeilConjectures.CurveTrace.FiniteHom.resolution σ A).X q) ≫
    𝟙 _ ≫ (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).map ((WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A).f q) = _
  rw [Category.id_comp]
  simp only [WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_f, Functor.map_comp]

end WeilConjectures.CurveTrace.FiniteHom

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G : Type} [Monoid G] [Finite G]
  (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)

variable {M : Type} [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback_comparison (q : ℕ) :
    (WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback f σ A).f q ≫
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X))
          ((WeilConjectures.CurveTrace.FiniteHom.actionResolution (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A)).X q)).hom =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) ((WeilConjectures.CurveTrace.FiniteHom.actionResolution A).X q)).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map (WeilConjectures.CurveTrace.FiniteHom.sectionsActionPullback f A q) := by
  rw [WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback_f, WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_f]
  exact WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite_map σ
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) (FiniteFields.Etale.smallEtalePullback f)
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)) (WeilConjectures.CurveTrace.Godement.sectionsPullback f)
    ((WeilConjectures.CurveTrace.FiniteHom.actionResolution A).X q) _ ((WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback f A).f q)

end WeilConjectures.CurveTrace.FiniteHom

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G : Type} [Monoid G] [Finite G]
  (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G) (n : ℕ) (hA : n • 𝟙 A.V = 0)
  (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]

set_option maxHeartbeats 800000 in
theorem _root_.solution :
    WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback f (WeilConjectures.CurveTrace.FiniteHom.moduleAction n G P) A ≫
        (WeilConjectures.CurveTrace.FiniteHom.globalModuleHomNatIso (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
          (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) P).hom =
      (WeilConjectures.CurveTrace.FiniteHom.globalModuleHomNatIso A n hA P).hom ≫
        ((WeilConjectures.CurveTrace.moduleLinearHom P).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (WeilConjectures.CurveTrace.FiniteHom.actionGroupNatPullback f A n hA) := by
  ext q : 1
  let σ := WeilConjectures.CurveTrace.FiniteHom.moduleAction n G P
  let B := ((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A
  let hB := WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA
  let φ := (WeilConjectures.CurveTrace.FiniteHom.actionGroupNatPullback f A n hA).f q
  let KA := (WeilConjectures.CurveTrace.FiniteHom.groupNat A n hA).X q
  let KB := (WeilConjectures.CurveTrace.FiniteHom.groupNat B n hB).X q
  let H := WeilConjectures.CurveTrace.FiniteHom.moduleActionFunctor n G ⋙ WeilConjectures.CurveTrace.FiniteHom.functor (C := Ab.{1}) σ
  let J := WeilConjectures.CurveTrace.moduleLinearHom P
  let u := (WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback f σ A).f q
  let eA := (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) ((WeilConjectures.CurveTrace.FiniteHom.actionResolution A).X q)).hom
  let eB := (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)) ((WeilConjectures.CurveTrace.FiniteHom.actionResolution B).X q)).hom
  let fA := (WeilConjectures.CurveTrace.FiniteHom.functor (C := Ab.{1}) σ).map (WeilConjectures.CurveTrace.FiniteHom.coefficientsActionIso A n hA q).hom
  let fB := (WeilConjectures.CurveTrace.FiniteHom.functor (C := Ab.{1}) σ).map (WeilConjectures.CurveTrace.FiniteHom.coefficientsActionIso B n hB q).hom
  let gA : H.obj KA ⟶ J.obj KA := (WeilConjectures.CurveTrace.FiniteHom.moduleHomNatIso n G P).hom.app KA
  let gB : H.obj KB ⟶ J.obj KB := (WeilConjectures.CurveTrace.FiniteHom.moduleHomNatIso n G P).hom.app KB
  let v := (WeilConjectures.CurveTrace.FiniteHom.functor (C := Ab.{1}) σ).map (WeilConjectures.CurveTrace.FiniteHom.sectionsActionPullback f A q)
  let w : H.obj KA ⟶ H.obj KB := H.map φ
  let z : J.obj KA ⟶ J.obj KB := J.map φ
  have h₀ : u ≫ eB = eA ≫ v := WeilConjectures.CurveTrace.FiniteHom.natSectionsPullback_comparison f A σ q
  have h₁ : v ≫ fB = fA ≫ w := by
    exact ((Functor.map_commSq (WeilConjectures.CurveTrace.FiniteHom.functor (C := Ab.{1}) σ)
      ⟨WeilConjectures.CurveTrace.FiniteHom.coefficientsActionIso_pullback A n hA f q⟩)).w
  have h₂ : w ≫ gB = gA ≫ z := (WeilConjectures.CurveTrace.FiniteHom.moduleHomNatIso n G P).hom.naturality φ
  have s₀ : CommSq (C := Ab.{1}) u eA eB v := ⟨h₀⟩
  have s₁ : CommSq (C := Ab.{1}) v fA fB w := ⟨h₁⟩
  have s₂ : CommSq (C := Ab.{1}) (W := H.obj KA) (X := H.obj KB)
      (Y := J.obj KA) (Z := J.obj KB) w gA gB z := ⟨h₂⟩
  have h₀₁₂ := (s₀.vert_comp s₁).vert_comp s₂
  simp only [comp_f, Functor.mapHomologicalComplex_map_f, WeilConjectures.CurveTrace.FiniteHom.globalModuleHomNatIso_f]
  change u ≫ (eB ≫ fB ≫ gB) = (eA ≫ fA ≫ gA) ≫ z
  exact (congrArg (u ≫ ·) (Category.assoc eB fB gB)).symm.trans
    (h₀₁₂.w.trans (congrArg (· ≫ z) (Category.assoc eA fA gA)))

end WeilConjectures.CurveTrace.FiniteHom

end

end
