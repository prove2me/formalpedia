-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.BoundaryRetraction.excision_homology_zero_isSplitMono
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:00:46.271358+00:00
-- url     : https://prove2.me/submissions/0d15a6e6-19a1-4dd6-9637-ed5e3f03f791

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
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
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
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
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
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
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_4a.hex_f0.Def_WeilConjectures_CurveTrace_PerfectConstantSectionsFunctoriality
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_68.hex_71.Def_WeilConjectures_CurveTrace_PerfectNormalizedLambdaSequenceForget
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_a6.hex_27.Def_WeilConjectures_CurveTrace_TwistRootBoundaryRetraction
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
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
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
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
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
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
import Theorems.hex_8c.hex_f5.Thm_WeilConjectures_CurveTrace_Twist_BoundaryRetraction_constantSectionsPullback_isSplitMono
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.CurveTrace.Twist.BoundaryRetraction

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000


theorem _root_.WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_square {C : Type*} [Category C] {A B A' B' : C} (a : A ⟶ B) (b : A' ⟶ B')
    (eA : A ≅ A') (eB : B ⟶ B') (h : a ≫ eB = eA.hom ≫ b) [IsSplitMono b] : IsSplitMono a :=
  IsSplitMono.mk' ⟨eB ≫ retraction b ≫ eA.inv, by rw [reassoc_of% h]; simp⟩


theorem _root_.WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_forget {n : ℕ} {P Q : ModuleCat.{1} (ZMod n)} (f : P ⟶ Q)
    [IsSplitMono ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map f)] : IsSplitMono f := by
  have hρ := IsSplitMono.id ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map f)
  let ρ' : (Q : Type 1) →+ (P : Type 1) :=
    (retraction ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map f)).hom
  refine IsSplitMono.mk' ⟨ModuleCat.ofHom ({ ρ' with map_smul' := ZMod.map_smul ρ' } :
      Q →ₗ[ZMod n] P), ?_⟩
  ext x
  exact ConcreteCategory.congr_hom hρ x

section Constant

variable {X : Scheme.{0}} (A : Ab.{1})

variable {Z : Scheme.{0}} (i : Z ⟶ X) {K : Type} [Field K] [IsAlgClosed K]
  (c : X ⟶ Spec (.of K)) [IsFinite (i ≫ c)]

end Constant

section Godement

variable {X : Scheme.{0}}

theorem _root_.WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsCyclesIso_hom_iCycles (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsCyclesIso F).hom ≫ ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).obj F).iCycles 0 =
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map ((WeilConjectures.CurveTrace.Godement.unit X).app F) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

theorem _root_.WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso_naturality {F F' : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (u : F ⟶ F') :
    homologyMap ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map u) 0 ≫
        (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso F').hom =
      (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso F).hom ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map u := by
  have key : (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsCyclesIso F).hom ≫
      cyclesMap ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map u) 0 =
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map u ≫ (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsCyclesIso F').hom := by
    rw [← cancel_mono (((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).obj F').iCycles 0),
      Category.assoc, cyclesMap_i, ← Category.assoc, WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsCyclesIso_hom_iCycles,
      Category.assoc, WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsCyclesIso_hom_iCycles]
    change WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map _ ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map _ =
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map _ ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((WeilConjectures.CurveTrace.Godement.unit X).naturality u).symm
  simp only [WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]


theorem _root_.WeilConjectures.CurveTrace.Twist.BoundaryRetraction.sections_unit_eq {Z : Scheme.{0}} (i : Z ⟶ X) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction i).unit.app F) ≫
        (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i ((FiniteFields.Etale.smallEtalePullback i).obj F)).inv =
      (WeilConjectures.CurveTrace.Godement.sectionsPullback i).app F := by
  rw [Iso.comp_inv_eq]
  ext a
  change a ≫ (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction i).unit.app F =
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction i).homEquiv _ _
      ((WeilConjectures.Etale.constIso i (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫
        ((WeilConjectures.Etale.constIso i (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫ (FiniteFields.Etale.smallEtalePullback i).map a))
  rw [Iso.hom_inv_id_assoc, Adjunction.homEquiv_unit]
  exact (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction i).unit.naturality a

end Godement


theorem _root_.WeilConjectures.CurveTrace.Twist.BoundaryRetraction.forget_homologyMap_square {n : ℕ} {K L : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ}
    (φ : K ⟶ L) (q : ℤ) :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map (homologyMap φ q) ≫
        ((L.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).inv =
      ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).inv ≫
        homologyMap (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex _).map φ) q := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have h := ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ q).map φ)
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})
  erw [h, Iso.inv_hom_id_assoc]
  rfl

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {K : Type} [Field K] [IsAlgClosed K] [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [IsFinite (i ≫ c)] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

omit [IsIntegral X] [SmoothOfRelativeDimension 1 c] [IsProper c] in
theorem _root_.solution [PreconnectedSpace X]
    (t : WeilConjectures.Etale.FibPt (i ≫ c) (𝟙 (Spec (.of K)))) :
    IsSplitMono (homologyMap (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i (WeilConjectures.Etale.const X (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g 0) := by
  let F := WeilConjectures.Etale.const X (AddCommGrpCat.of M)
  let E := WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplexForgetIso i F n (WeilConjectures.CurveTrace.constantModuleKilled n M X)
  haveI h6 := WeilConjectures.CurveTrace.Twist.BoundaryRetraction.constantSectionsPullback_isSplitMono (AddCommGrpCat.of M) i c t
  haveI h5 : IsSplitMono (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.Etale.excisionComplex i F).g) :=
    WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_square _ (WeilConjectures.CurveTrace.constantSectionsPullback i (AddCommGrpCat.of M)) (Iso.refl _)
      ((WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i ((FiniteFields.Etale.smallEtalePullback i).obj F)).inv ≫
        WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map (WeilConjectures.Etale.constIso i (AddCommGrpCat.of M)).hom) (by
          rw [Iso.refl_hom, Category.id_comp, ← Category.assoc]
          change _ = (WeilConjectures.CurveTrace.Godement.sectionsPullback i).app F ≫ _
          rw [← WeilConjectures.CurveTrace.Twist.BoundaryRetraction.sections_unit_eq i F]
          rfl)
  haveI h4 : IsSplitMono (homologyMap ((WeilConjectures.Etale.excisionComplex i F).map
      (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X)).g 0) :=
    WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_square _ _ (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso _) (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso _).hom
      (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.natSectionsHomologyIso_naturality _)
  haveI h3 : IsSplitMono (homologyMap (((WeilConjectures.Etale.excisionComplex i F).map
      (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X)).map
        (ComplexShape.embeddingUpNat.extendFunctor Ab.{1})).g 0) :=
    WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_square _ _ (extendHomologyIso _ ComplexShape.embeddingUpNat (j := 0) rfl)
      (extendHomologyIso _ ComplexShape.embeddingUpNat (j := 0) rfl).hom
      (extendHomologyIso_hom_naturality _ _ _)
  haveI h2 : IsSplitMono (homologyMap (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
      _).map (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i F n (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g) 0) :=
    WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_square _ _ ((homologyFunctor _ _ 0).mapIso (ShortComplex.π₂.mapIso E))
      (homologyMap E.hom.τ₃ 0) (by
        change _ = homologyMap E.hom.τ₂ 0 ≫ _
        rw [← homologyMap_comp, ← homologyMap_comp]
        exact congrArg (fun φ => homologyMap φ 0) E.hom.comm₂₃.symm)
  haveI h1 : IsSplitMono ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).map
      (homologyMap (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i F n (WeilConjectures.CurveTrace.constantModuleKilled n M X)).g 0)) :=
    WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_square _ _ ((((WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i F n
        (WeilConjectures.CurveTrace.constantModuleKilled n M X)).X₂.sc 0).mapHomologyIso _).symm)
      (((WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex i F n
        (WeilConjectures.CurveTrace.constantModuleKilled n M X)).X₃.sc 0).mapHomologyIso _).inv
      (WeilConjectures.CurveTrace.Twist.BoundaryRetraction.forget_homologyMap_square _ 0)
  exact WeilConjectures.CurveTrace.Twist.BoundaryRetraction.isSplitMono_of_forget _

end WeilConjectures.CurveTrace.Twist.BoundaryRetraction

end

end
