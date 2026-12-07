-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.shriekGen_onComplex
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.625477+00:00
-- url     : https://prove2.me/submissions/72a6417f-13ec-43a3-9e25-a9185eb96799

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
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
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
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
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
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
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Definitions.hex_92.hex_ec.Def_WeilConjectures_CurveTrace_TraceGodementTotalOnComplexShriek
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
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
import Theorems.hex_b0.hex_46.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_Q
import Theorems.hex_6e.hex_6c.Thm_WeilConjectures_CurveTrace_Trace_derivedCompIso_inv_Q
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]


theorem _root_.WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section DerivedQ

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]


theorem _root_.WeilConjectures.CurveTrace.Trace.derivedCompNatCompInvIso_Q {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory D']
    (J : C ⥤ D') (K : D' ⥤ E) [J.Additive] [K.Additive] [PreservesFiniteLimits J]
    [PreservesFiniteColimits J] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (s : F ⋙ H ≅ J ⋙ K) (P : CochainComplex C ℤ) :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedCompIso F H ≪≫ WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedNatIso s ≪≫ (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedCompIso J K).symm).hom.app
        (DerivedCategory.Q.obj P) =
      H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        H.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).hom.app P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex s (.up ℤ)).hom.app P) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ K)) (.up ℤ)).inv.app P) ≫
        K.mapDerivedCategoryFactors.inv.app ((J.mapHomologicalComplex (.up ℤ)).obj P) ≫
        K.mapDerivedCategory.map (J.mapDerivedCategoryFactors.inv.app P) := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, WeilConjectures.CurveTrace.Trace.derivedCompIso_Q, WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedNatIso_Q,
    WeilConjectures.CurveTrace.Trace.derivedCompIso_inv_Q, Category.assoc, Iso.inv_hom_id_app_assoc]

end DerivedQ

section DerivedQNative

end DerivedQNative

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]


lemma _root_.WeilConjectures.CurveTrace.Trace.exactDerivedPlusFactors_hom_app (X : DerivedCategory.Plus C) :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFactors F).hom.app X = 𝟙 _ :=
  rfl


lemma _root_.WeilConjectures.CurveTrace.Trace.exactDerivedPlusFunctor_ι_map {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor F).map f) =
      F.mapDerivedCategory.map (DerivedCategory.Plus.ι.map f) :=
  rfl


lemma _root_.WeilConjectures.CurveTrace.Trace.onComplexIso_hom_ι (P : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso F P).hom =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app P.obj) ≫
        F.mapDerivedCategoryFactors.hom.app P.obj ≫
        (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P.obj) := by
  simp only [WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    WeilConjectures.CurveTrace.Trace.exactDerivedPlusFactors_hom_app]
  exact Category.id_comp _

end OnComplexGeneric

section TotalPull

end TotalPull

section FrobTotal

open CategoryTheory.Abelian

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

section FrobTotal

open CategoryTheory.Abelian


theorem _root_.WeilConjectures.CurveTrace.Trace.onComplex_cancel_aux {C : Type*} [Category C]
    {X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 Y : C}
    {a : X0 ⟶ X1} {b : X1 ⟶ X2} {k : X2 ⟶ X3} {g1 : X3 ⟶ X4} {g2 : X4 ⟶ X5} {g3 : X5 ⟶ X6}
    {ei : X6 ⟶ X7} {fi : X7 ⟶ X8} {f : X8 ⟶ X7} {qi : X7 ⟶ X9} {q : X9 ⟶ X7} {e : X7 ⟶ X6}
    {w1 : X6 ⟶ X10} {qi' : X2 ⟶ X11} {q' : X11 ⟶ X2} {w2 : X3 ⟶ Y} {y : Y ⟶ X10} {S : X3 ⟶ X6}
    (hf : fi ≫ f = 𝟙 _) (hq : qi ≫ q = 𝟙 _) (he : ei ≫ e = 𝟙 _) (hq' : qi' ≫ q' = 𝟙 _)
    (hγ : g1 ≫ g2 ≫ g3 = S) (hW : S ≫ w1 = w2 ≫ y) :
    a ≫ (b ≫ k ≫ g1 ≫ g2 ≫ g3 ≫ ei ≫ fi) ≫ f ≫ qi ≫ q ≫ e ≫ w1 =
      a ≫ b ≫ qi' ≫ q' ≫ k ≫ w2 ≫ y := by
  simp only [Category.assoc, reassoc_of% hf, reassoc_of% hq, reassoc_of% he, reassoc_of% hq',
    reassoc_of% hγ, hW]


theorem _root_.WeilConjectures.CurveTrace.Trace.onComplex_cancel_aux' {C : Type*} [Category C]
    {X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 Y : C}
    {a : X0 ⟶ X1} {b : X1 ⟶ X2} {k k' : X2 ⟶ X3} {g1 : X3 ⟶ X4} {g2 : X4 ⟶ X5} {g3 : X5 ⟶ X6}
    {ei : X6 ⟶ X7} {fi : X7 ⟶ X8} {f : X8 ⟶ X7} {qi : X7 ⟶ X9} {q : X9 ⟶ X7} {e : X7 ⟶ X6}
    {w1 : X6 ⟶ X10} {qi' : X2 ⟶ X11} {q' : X11 ⟶ X2} {w2 : X3 ⟶ Y} {y : Y ⟶ X10} {S : X3 ⟶ X6}
    (hf : fi ≫ f = 𝟙 _) (hq : qi ≫ q = 𝟙 _) (he : ei ≫ e = 𝟙 _) (hq' : qi' ≫ q' = 𝟙 _)
    (hγ : g1 ≫ g2 ≫ g3 = S) (hW : S ≫ w1 = w2 ≫ y) (hk : k = k') :
    a ≫ (b ≫ k ≫ g1 ≫ g2 ≫ g3 ≫ ei ≫ fi) ≫ f ≫ qi ≫ q ≫ e ≫ w1 =
      a ≫ b ≫ qi' ≫ q' ≫ k' ≫ w2 ≫ y := by
  subst hk
  exact WeilConjectures.CurveTrace.Trace.onComplex_cancel_aux hf hq he hq' hγ hW

section ShriekGeneric

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) (G : B ⥤ B) (P : A ⥤ A) [F.Additive] [G.Additive] [P.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (β : F ⋙ G ≅ P ⋙ F)

include β


theorem _root_.WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso_Q (X : CochainComplex A ℤ) :
    (WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso F G P β).hom.app (DerivedCategory.Q.obj X) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj X) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app X) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex β (.up ℤ)).hom.app X) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (P ⋙ F)) (.up ℤ)).inv.app X) ≫
        F.mapDerivedCategoryFactors.inv.app ((P.mapHomologicalComplex (.up ℤ)).obj X) ≫
        F.mapDerivedCategory.map (P.mapDerivedCategoryFactors.inv.app X) :=
  WeilConjectures.CurveTrace.Trace.derivedCompNatCompInvIso_Q F G P F β X

set_option maxHeartbeats 400000 in

lemma _root_.WeilConjectures.CurveTrace.Trace.shriekGen_c1 (Z : CochainComplex.Plus A) :
    DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.Trace.shriekGenPlusIso F G P β).hom.app (DerivedCategory.Plus.Q.obj Z)) =
      (WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso F G P β).hom.app
          (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj Z)) := by
  simp only [WeilConjectures.CurveTrace.Trace.shriekGenPlusIso, NatIso.ofComponents_hom_app, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.app_hom] <;> rfl

set_option maxHeartbeats 400000 in

lemma _root_.WeilConjectures.CurveTrace.Trace.shriekGen_n (Z : CochainComplex.Plus A) :
    (WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso F G P β).hom.app
          (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj Z)) ≫
      (F).mapDerivedCategory.map
        ((P).mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso _).hom.app Z.obj)) =
    (G).mapDerivedCategory.map
        ((F).mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso _).hom.app Z.obj)) ≫
      (WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso F G P β).hom.app (DerivedCategory.Q.obj Z.obj) :=
  ((WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso F G P β).hom.naturality
    ((DerivedCategory.quotientCompQhIso _).hom.app Z.obj)).symm

set_option maxHeartbeats 400000 in

lemma _root_.WeilConjectures.CurveTrace.Trace.shriekGen_γ (Z : CochainComplex.Plus A) :
    DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (F ⋙
          G)) (.up ℤ)).hom.app Z.obj) ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (β) (.up ℤ)).hom.app
          Z.obj) ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (P ⋙
          F)) (.up ℤ)).inv.app Z.obj) =
      DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z).hom := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i
  simp [WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus, Functor.mapHomologicalComplexCompIso]
  erw [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 400000 in

lemma _root_.WeilConjectures.CurveTrace.Trace.shriekGen_W (Z : CochainComplex.Plus A) :
    DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z).hom ≫
      (DerivedCategory.quotientCompQhIso _).inv.app
        ((F).mapHomologicalComplex (.up ℤ) |>.obj
          (((P).mapHomologicalComplex
            (.up ℤ)).obj Z.obj)) =
      (DerivedCategory.quotientCompQhIso _).inv.app
        (((G).mapHomologicalComplex (.up ℤ)).obj
          (((F).mapHomologicalComplex (.up ℤ)).obj
            Z.obj)) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z)) :=
  (DerivedCategory.quotientCompQhIso _).inv.naturality _

set_option maxHeartbeats 400000 in

private lemma shriekGen_cancel_f (Z : CochainComplex.Plus A) :
    (F).mapDerivedCategory.map ((P).mapDerivedCategoryFactors.inv.app Z.obj) ≫
      (F).mapDerivedCategory.map ((P).mapDerivedCategoryFactors.hom.app Z.obj) = 𝟙 _ := by
  rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact CategoryTheory.Functor.map_id _ _

set_option maxHeartbeats 400000 in

private lemma shriekGen_cancel_q (Z : CochainComplex.Plus A) :
    (F).mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso (A)).inv.app
        (((P).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj)) ≫
      (F).mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso (A)).hom.app ((P).mapCochainComplexPlus.obj Z).obj) = 𝟙 _ :=
  (Functor.map_comp _ _ _).symm.trans
    ((congrArg (F).mapDerivedCategory.map (Iso.inv_hom_id_app (DerivedCategory.quotientCompQhIso (A)) _)).trans
      (CategoryTheory.Functor.map_id _ _))

set_option maxHeartbeats 400000 in

private lemma shriekGen_cancel_e (Z : CochainComplex.Plus A) :
    (F).mapDerivedCategoryFactors.inv.app (((P).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj) ≫
      (F).mapDerivedCategoryFactors.hom.app ((P).mapCochainComplexPlus.obj Z).obj = 𝟙 _ :=
  Iso.inv_hom_id_app _ _

set_option maxHeartbeats 400000 in

private lemma shriekGen_cancel_q' (Z : CochainComplex.Plus A) :
    (G).mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso (B)).inv.app (((F).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj)) ≫
      (G).mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso (B)).hom.app ((F).mapCochainComplexPlus.obj Z).obj) = 𝟙 _ :=
  (Functor.map_comp _ _ _).symm.trans
    ((congrArg (G).mapDerivedCategory.map (Iso.inv_hom_id_app (DerivedCategory.quotientCompQhIso (B)) _)).trans
      (CategoryTheory.Functor.map_id _ _))

set_option maxHeartbeats 400000 in

private lemma shriekGen_cancel_W (Z : CochainComplex.Plus A) :
    DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z).hom ≫
      (DerivedCategory.quotientCompQhIso (B)).inv.app (((F).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((P).mapCochainComplexPlus.obj Z).obj) =
    (DerivedCategory.quotientCompQhIso (B)).inv.app (((G).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((F).mapCochainComplexPlus.obj Z).obj) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z)) :=
  WeilConjectures.CurveTrace.Trace.shriekGen_W F G P β Z

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.shriekGen_core
    (Z : CochainComplex.Plus A) :
    (G).mapDerivedCategory.map
            ((F).mapDerivedCategory.map
              ((DerivedCategory.quotientCompQhIso (A)).hom.app Z.obj)) ≫
          ((G).mapDerivedCategory.map
                ((F).mapDerivedCategoryFactors.hom.app Z.obj) ≫
              (G).mapDerivedCategoryFactors.hom.app
                  (((F).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z.obj) ≫
                DerivedCategory.Q.map
                    ((Functor.mapHomologicalComplexCompIso
                            (Iso.refl
                              (F ⋙ G))
                            (ComplexShape.up ℤ)).hom.app
                      Z.obj) ≫
                  DerivedCategory.Q.map
                      ((NatIso.mapHomologicalComplex
                              (β)
                              (ComplexShape.up ℤ)).hom.app
                        Z.obj) ≫
                    DerivedCategory.Q.map
                        ((Functor.mapHomologicalComplexCompIso
                                (Iso.refl
                                  (P ⋙
                                    F))
                                (ComplexShape.up ℤ)).inv.app
                          Z.obj) ≫
                      (F).mapDerivedCategoryFactors.inv.app
                          (((P).mapHomologicalComplex
                                (ComplexShape.up ℤ)).obj
                            Z.obj) ≫
                        (F).mapDerivedCategory.map
                          ((P).mapDerivedCategoryFactors.inv.app
                            Z.obj)) ≫
            (F).mapDerivedCategory.map
                ((P).mapDerivedCategoryFactors.hom.app Z.obj) ≫
              (F).mapDerivedCategory.map
                  ((DerivedCategory.quotientCompQhIso (A)).inv.app
                    (((P).mapHomologicalComplex
                          (ComplexShape.up ℤ)).obj
                      Z.obj)) ≫
                (F).mapDerivedCategory.map
                    ((DerivedCategory.quotientCompQhIso (A)).hom.app
                      ((P).mapCochainComplexPlus.obj Z).obj) ≫
                  (F).mapDerivedCategoryFactors.hom.app
                      ((P).mapCochainComplexPlus.obj Z).obj ≫
                    (DerivedCategory.quotientCompQhIso (B)).inv.app
                      (((F).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                        ((P).mapCochainComplexPlus.obj Z).obj) =
        (G).mapDerivedCategory.map
            ((F).mapDerivedCategory.map
              ((DerivedCategory.quotientCompQhIso (A)).hom.app Z.obj)) ≫
          (G).mapDerivedCategory.map
              ((F).mapDerivedCategoryFactors.hom.app Z.obj) ≫
            (G).mapDerivedCategory.map
                ((DerivedCategory.quotientCompQhIso (B)).inv.app
                  (((F).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                    Z.obj)) ≫
              (G).mapDerivedCategory.map
                  ((DerivedCategory.quotientCompQhIso (B)).hom.app
                    ((F).mapCochainComplexPlus.obj Z).obj) ≫
                (G).mapDerivedCategoryFactors.hom.app
                    ((F).mapCochainComplexPlus.obj Z).obj ≫
                  (DerivedCategory.quotientCompQhIso (B)).inv.app
                      (((G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
                        ((F).mapCochainComplexPlus.obj Z).obj) ≫
                    DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z)) := by
  have hγ := WeilConjectures.CurveTrace.Trace.shriekGen_γ F G P β Z
  exact WeilConjectures.CurveTrace.Trace.onComplex_cancel_aux' (shriekGen_cancel_f F G P β Z) (shriekGen_cancel_q F G P β Z)
    (shriekGen_cancel_e F G P β Z) (shriekGen_cancel_q' F G P β Z) hγ (shriekGen_cancel_W F G P β Z) rfl

set_option maxHeartbeats 400000 in
theorem _root_.solution
    (Z : CochainComplex.Plus A) :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (G)).map
        (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (F) Z).inv ≫
      (WeilConjectures.CurveTrace.Trace.shriekGenPlusIso F G P β).hom.app (DerivedCategory.Plus.Q.obj Z) ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor F).map
        (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (P) Z).hom ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (F)
        ((P).mapCochainComplexPlus.obj Z)).hom =
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (G)
        ((F).mapCochainComplexPlus.obj Z)).hom ≫
      DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Trace.shriekGenBaseChangePlus F G P β Z) := by
  have hc1 := WeilConjectures.CurveTrace.Trace.shriekGen_c1 F G P β Z
  have hn := WeilConjectures.CurveTrace.Trace.shriekGen_n F G P β Z
  have hγ := WeilConjectures.CurveTrace.Trace.shriekGen_γ F G P β Z
  rw [← cancel_epi ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (G)).map
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (F) Z).hom),
    Iso.map_hom_inv_id_assoc]
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp]
  rw [hc1]
  simp only [WeilConjectures.CurveTrace.Trace.exactDerivedPlusFunctor_ι_map, WeilConjectures.CurveTrace.Trace.onComplexIso_hom_ι,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, WeilConjectures.CurveTrace.Trace.shriekGenDerivedIso_Q]
  exact WeilConjectures.CurveTrace.Trace.shriekGen_core F G P β Z

end ShriekGeneric

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end
