-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.exists_openClosed_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T19:17:09.709818+00:00
-- url     : https://prove2.me/submissions/662d9568-479e-4c30-b26c-c689f7dace04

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
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_fc.hex_0b.Def_WeilConjectures_CurveTrace_TraceCompactFrobeniusTransport
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Definitions.hex_ca.hex_6f.Def_WeilConjectures_CurveTrace_TraceConjugateHeavy
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_cc.hex_c6.Def_WeilConjectures_CurveTrace_TraceExcision
import Definitions.hex_4e.hex_7b.Def_WeilConjectures_CurveTrace_TraceExcisionHeavy
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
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
import Theorems.hex_bb.hex_11.Thm_NeronModelInfra_finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
import Theorems.hex_dc.hex_37.Thm_WeilConjectures_CurveTrace_CompactFrobenius_nativeOriginalCompactFrobenius_naturality
import Theorems.hex_c0.hex_7d.Thm_WeilConjectures_CurveTrace_PullbackCoh_PhiLambda_coh
import Theorems.hex_d9.hex_e5.Thm_WeilConjectures_CurveTrace_Trace_exists_closed_comparison
import Theorems.hex_bb.hex_51.Thm_WeilConjectures_CurveTrace_Trace_hasDerivedTrace_compact_transport_strict
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditiveFormalism

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

universe u v

section Algebra

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.of_iso {A B : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) {t : WeilConjectures.CurveTrace.TraceQuot (R := R)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := by
  obtain ⟨P, h₁, h₂, hP, e', c, hc, rfl⟩ := h
  refine ⟨P, h₁, h₂, hP, e' ≪≫ e, c, ?_, rfl⟩
  simp only [Iso.trans_hom, ← Category.assoc, hc]
  simp only [Category.assoc, he]

end Algebra

section Unique

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Unique

section Sheaves

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

end Sheaves

section Terms

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Terms

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.end_pow_comm {C : Type*} [Category C] {A B : C} (e : A ⟶ B) (f : End A) (g : End B)
    (h : f ≫ e = e ≫ g) (r : ℕ) : (f ^ r : End A) ≫ e = e ≫ (g ^ r : End B) := by
  induction r with
  | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
  | succ r ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, Category.assoc, h, ← Category.assoc, ih,
      Category.assoc]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.PullbackCoh

open ParallelComponents.Pasting

open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight pullbackComp_conj_inv
  eqToHom_conj)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "𝒜" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

section Conj

variable {C D : Type*} [Category C] [Category D]

variable {A B E F₀ : Type*} [Category A] [Category B] [Category E] [Category F₀]

end Conj

section Basic

end Basic

section Setting

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

end Setting

section Setting2

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

end Setting2

section Geom

open WeilConjectures.CurveTrace.Trace CompactFrobenius

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

end Geom

section LambdaForget

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

variable (n : ℕ)

section PhiLambda

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]

end PhiLambda

section PhiLambdaCoh

variable {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]
  (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
  (HU : IsPullback FU iU iU σ) (H' : IsPullback F' (ι ≫ iU) (ι ≫ iU) σ)
  (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π')

end PhiLambdaCoh

end LambdaForget

section PhiLambdaGen

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

variable (n : ℕ) {U U' Ub Ub' Xb : Scheme.{0}}
  (j' : U' ⟶ U) [IsOpenImmersion j'] (πU : Ub ⟶ U) (π' : Ub' ⟶ U')
  (ι : Ub' ⟶ Ub) [IsOpenImmersion ι] (H₁ : IsPullback π' ι j' πU)
  (iU : Ub ⟶ Xb) [IsOpenImmersion iU]

variable (iU' : Ub' ⟶ Xb) [IsOpenImmersion iU'] (hι : ι ≫ iU = iU')

theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.ΦΛ'_coh (σ : Xb ⟶ Xb) (FU : Ub ⟶ Ub) (F' : Ub' ⟶ Ub')
    (HU : IsPullback FU iU iU σ) (H'' : IsPullback F' iU' iU' σ)
    (hU : FU ≫ πU = πU) (h' : F' ≫ π' = π') (N : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U' n) :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).map (WeilConjectures.CurveTrace.PullbackCoh.ΦΛ' n j' πU π' ι H₁ iU iU' hι N) ≫
        (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso n iU' σ F' iU' H'').hom.app ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π').obj N) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek iU' n).map ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientDescentIso n π' F' h').hom.app N) =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackIso n iU σ FU iU HU).hom.app
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n πU).obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).obj N)) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek iU n).map ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientDescentIso n πU FU hU).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).obj N)) ≫
        WeilConjectures.CurveTrace.PullbackCoh.ΦΛ' n j' πU π' ι H₁ iU iU' hι N := by
  subst hι
  simp only [WeilConjectures.CurveTrace.PullbackCoh.ΦΛ', eqToHom_refl, Category.comp_id]
  exact WeilConjectures.CurveTrace.PullbackCoh.PhiLambda_coh n j' πU π' ι H₁ iU σ FU F' HU H'' hU h' N

end PhiLambdaGen

section OpenSide

open WeilConjectures.CurveTrace.Trace CoefficientComplex CoefficientComplex.Coefficients
  CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U U' : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j']

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable (L : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U' n) ℤ) (m : ℤ) [L.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) m]

set_option maxHeartbeats 400000 in
theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.openΦ_coh (N : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U' n) :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).map (WeilConjectures.CurveTrace.PullbackCoh.openΦ n c jX j' N) ≫
        (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c (j' ≫ jX)).app N =
      (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c jX).app ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).obj N) ≫ WeilConjectures.CurveTrace.PullbackCoh.openΦ n c jX j' N := by
  rw [WeilConjectures.CurveTrace.Trace.shriekPullBeta_app, WeilConjectures.CurveTrace.Trace.shriekPullBeta_app, Category.assoc]
  have key := WeilConjectures.CurveTrace.PullbackCoh.ΦΛ'_coh n j' (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c jX)
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c (j' ≫ jX)) (WeilConjectures.CurveTrace.Trace.compactGeometricOpenMap c jX j')
    (WeilConjectures.CurveTrace.Trace.compactGeometricOpenMap_isPullback c jX j').flip (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c jX)
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c (j' ≫ jX)) (WeilConjectures.CurveTrace.Trace.compactGeometricOpenMap_inclusion c jX j')
    (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c jX).hom
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c (j' ≫ jX)).hom
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c jX) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c (j' ≫ jX))
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p c jX)
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p c (j' ≫ jX)) N
  convert key using 3 <;> simp only [Functor.comp_obj]

set_option maxHeartbeats 400000 in
theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.openStrictIso_frob :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.map
        (WeilConjectures.CurveTrace.PullbackCoh.openStrictIso n c jX j' L m).hom ≫ WeilConjectures.CurveTrace.Trace.shriekPullBetaPlus n p c (j' ≫ jX) L m =
      WeilConjectures.CurveTrace.Trace.shriekPullBetaPlus n p c jX (((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj L) m ≫ (WeilConjectures.CurveTrace.PullbackCoh.openStrictIso n c jX j' L m).hom := by
  apply ObjectProperty.hom_ext
  ext q : 1
  change (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).map (WeilConjectures.CurveTrace.PullbackCoh.openΦ n c jX j' (L.X q)) ≫
      (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c (j' ≫ jX)).app (L.X q) =
    (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c jX).app ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).obj (L.X q)) ≫ WeilConjectures.CurveTrace.PullbackCoh.openΦ n c jX j' (L.X q)
  exact WeilConjectures.CurveTrace.PullbackCoh.openΦ_coh n p c jX j' (L.X q)


theorem _root_.WeilConjectures.CurveTrace.PullbackCoh.hasDerivedTrace_open_shriek (r : ℕ) {t : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c (j' ≫ jX) (DerivedCategory.Plus.Q.obj ⟨L, m, inferInstance⟩))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c (j' ≫ jX) (DerivedCategory.Plus.Q.obj ⟨L, m, inferInstance⟩) r) t) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c jX (DerivedCategory.Plus.Q.obj
        ⟨((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L, m, inferInstance⟩))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c jX (DerivedCategory.Plus.Q.obj
        ⟨((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L, m, inferInstance⟩) r) t := by
  refine WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_transport_strict n p c (j' ≫ jX) jX L _ m
    (WeilConjectures.CurveTrace.PullbackCoh.openStrictIso n c jX j' L m).symm ?_ r h
  rw [Iso.symm_hom, ← cancel_epi ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.mapIso
      (WeilConjectures.CurveTrace.PullbackCoh.openStrictIso n c jX j' L m)).hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% (WeilConjectures.CurveTrace.PullbackCoh.openStrictIso_frob n p c jX j' L m),
    Iso.hom_inv_id, Category.comp_id]

end OpenSide

end WeilConjectures.CurveTrace.PullbackCoh

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

section Iso

variable {R : Type} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Iso

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section IsoK

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ) :
    WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j K r ≫ (DerivedCategory.Plus.ι.mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
    (DerivedCategory.Plus.ι.mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom ≫
      WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j L r := by
  simp only [Functor.mapIso_hom, WeilConjectures.CurveTrace.Trace.compactFrobenius, ← Functor.map_comp]
  congr 1
  exact WeilConjectures.CurveTrace.Trace.end_pow_comm _ _ _ (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius_naturality n p c j e.hom).symm r

end IsoK

section ExactDerived

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} [CategoryTheory.Category.{v₁} C]
  [CategoryTheory.Category.{v₂} D] [CategoryTheory.Category.{v₃} E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : C ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end ExactDerived

section Triangle

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L)
    (r : ℕ) {t : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j K) (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j K r) t) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j L) (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j L r) t :=
  h.of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)

end Triangle

section OpenClosed

variable {X U U' Z Zb : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j'] (iZ : Z ⟶ U) [IsClosedImmersion iZ]
  (cZ : Zb ⟶ Spec (.of κ)) (jZ : Z ⟶ Zb) [IsOpenImmersion jZ]

section Points

variable (r : ℕ) [NeZero r]

end Points

theorem _root_.solution [IsProper c] [IsProper (iZ ≫ jX ≫ c)]
    (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) {t₁ t₂ : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h₁ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c (j' ≫ jX) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n j').obj K))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c (j' ≫ jX) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n j').obj K) r) t₁)
    (h₂ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n (iZ ≫ jX ≫ c) (𝟙 Z) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n iZ).obj K))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p (iZ ≫ jX ≫ c) (𝟙 Z) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n iZ).obj K) r) t₂) :
    ∃ (S : ShortComplex (CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ)) (_ : S.ShortExact) (m : ℤ)
      (_ : S.X₁.IsStrictlyGE m) (_ : S.X₂.IsStrictlyGE m) (_ : S.X₃.IsStrictlyGE m)
      (_ : WeilConjectures.CurveTrace.Trace.plusOf n S.X₂ m ≅ K),
      WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c jX (WeilConjectures.CurveTrace.Trace.plusOf n S.X₁ m))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c jX (WeilConjectures.CurveTrace.Trace.plusOf n S.X₁ m) r) t₁ ∧
      WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c jX (WeilConjectures.CurveTrace.Trace.plusOf n S.X₃ m))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c jX (WeilConjectures.CurveTrace.Trace.plusOf n S.X₃ m) r) t₂ := by
  obtain ⟨m, hm⟩ := K.2
  haveI : K.obj.IsGE m := hm
  obtain ⟨G, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj m
  let eK : WeilConjectures.CurveTrace.Trace.plusOf n G m ≅ K := DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.quotientCompQhIso (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)).app G ≪≫ e.symm)
  haveI hL : CochainComplex.IsStrictlyGE
      (((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n j').mapHomologicalComplex (ComplexShape.up ℤ)).obj G) m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n j').map_isZero (G.isZero_of_isStrictlyGE m i hi)
  haveI hL' : CochainComplex.IsStrictlyGE (((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n j').mapHomologicalComplex (ComplexShape.up ℤ)).obj G)) m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j' n).map_isZero
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n j').map_isZero (G.isZero_of_isStrictlyGE m i hi))
  haveI h₃ : CochainComplex.IsStrictlyGE (((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n iZ ⋙
      WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj G) m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n iZ ⋙ WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n iZ).map_isZero
      (G.isZero_of_isStrictlyGE m i hi)
  refine ⟨WeilConjectures.CurveTrace.Trace.excisionΛ iZ j' hcompl n G, WeilConjectures.CurveTrace.Trace.excisionΛ_shortExact iZ j' hcompl n G, m, hL', ‹G.IsStrictlyGE m›,
    h₃, eK, ?_, ?_⟩
  · have h₁' := WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso n p c (j' ≫ jX)
      ((WeilConjectures.CurveTrace.Trace.pullbackPlus n j').mapIso eK.symm ≪≫
        WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n j') ⟨G, m, inferInstance⟩) r h₁
    exact WeilConjectures.CurveTrace.PullbackCoh.hasDerivedTrace_open_shriek n p c jX j'
      (((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n j').mapHomologicalComplex (ComplexShape.up ℤ)).obj G) m r h₁'
  · exact WeilConjectures.CurveTrace.Trace.exists_closed_comparison n p c jX iZ G m r
      (WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso n p (iZ ≫ jX ≫ c) (𝟙 Z) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n iZ).mapIso eK.symm) r h₂)

end OpenClosed

section Terms

end Terms

section Sheaves

end Sheaves

end WeilConjectures.CurveTrace.Trace

end

end
