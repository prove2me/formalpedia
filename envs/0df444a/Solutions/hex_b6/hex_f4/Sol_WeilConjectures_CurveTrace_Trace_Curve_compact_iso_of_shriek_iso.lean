-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.compact_iso_of_shriek_iso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:10:23.081477+00:00
-- url     : https://prove2.me/submissions/57828578-9634-4222-af4c-751d3da091d5

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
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
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Equiv.Opposite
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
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
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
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
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Iso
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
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
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
import Definitions.hex_81.hex_45.Def_WeilConjectures_CurveTrace_TraceCoefficientDerivedPullback
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_9c.hex_3f.Def_WeilConjectures_CurveTrace_TraceCurveNativeCompact
import Definitions.hex_96.hex_a5.Def_WeilConjectures_CurveTrace_TraceCurveNativeSingleFrobeniusData
import Definitions.hex_38.hex_66.Def_WeilConjectures_CurveTrace_TraceCurvePresentation
import Definitions.hex_93.hex_32.Def_WeilConjectures_CurveTrace_TraceCurveSingleTransport
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_7a.hex_35.Def_WeilConjectures_CurveTrace_TraceDerivedDescent
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_3a.hex_33.Def_WeilConjectures_TraceFormula_BoundedBelowConjugationReadback
import Definitions.hex_9b.hex_56.Def_WeilConjectures_TraceFormula_GlueNativeN1Data
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_17.hex_54.Thm_Algebra_IsStandardEtale_exists_isStandardEtale_tensorProduct_algEquiv_of_surjective
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain
import Theorems.hex_9c.hex_48.Thm_Algebra_Smooth_of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField
import Theorems.hex_eb.hex_74.Thm_Algebra_isReduced_tensorProduct_of_perfectField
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
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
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
import Theorems.hex_15.hex_fb.Thm_AlgebraicGeometry_exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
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
import Theorems.hex_de.hex_98.Thm_FiniteFields_zetaFunction_integral_presentation
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_1a.hex_3b.Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_09.hex_9c.Thm_Module_exists_projective_complex_quasiIso_of_flat_complex
import Theorems.hex_52.hex_4d.Thm_Module_quasiIso_baseChange_of_quasiIso_of_flat
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_bb.hex_11.Thm_NeronModelInfra_finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
import Theorems.hex_d3.hex_04.Thm_WeilConjectures_CurveTrace_Trace_Curve_coefficientSingleIso_frobenius
import Theorems.hex_15.hex_fe.Thm_WeilConjectures_CurveTrace_Trace_Curve_compactPresentationIso_frobenius
import Theorems.hex_fc.hex_36.Thm_WeilConjectures_CurveTrace_Trace_Curve_compactSource_derived_conjugation
import Theorems.hex_a4.hex_6c.Thm_WeilConjectures_CurveTrace_Trace_Curve_compactSource_native_R
import Theorems.hex_6a.hex_32.Thm_WeilConjectures_CurveTrace_Trace_compactFrobenius_transport
import Theorems.hex_f6.hex_3c.Thm_WeilConjectures_CurveTrace_Trace_onComplexIso_naturality
import Theorems.hex_26.hex_c7.Thm_WeilConjectures_TraceFormula_Glue_singleComp2_coh
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

open WeilConjectures.TraceFormula.Glue (singleComp2Iso singleComp2_coh)

open WeilConjectures.TraceFormula.Glue.Native

set_option maxHeartbeats 400000

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n] {k : Type} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p]
  {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j]
  (E : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSource_h2a : DerivedCategory.Plus.ι.map
    ((WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackPlusIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) (inv (WeilConjectures.Etale.tauSigma p f))
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j)
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p f j)).hom.app
      ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j))).obj
        (WeilConjectures.CurveTrace.Trace.singlePlus n E))) =
    (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackDerivedIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) (inv (WeilConjectures.Etale.tauSigma p f))
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j)
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p f j)).hom.app
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj
          ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ComplexShape.up ℤ) 0).obj E))) := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackPlusIso, NatIso.ofComponents_hom_app, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.app_hom]
  all_goals rfl

theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSource_h2b : DerivedCategory.Plus.ι.map
    ((WeilConjectures.CurveTrace.CompactFrobenius.compactCoefficientFrobeniusPlusIso n p f j).hom.app (WeilConjectures.CurveTrace.Trace.singlePlus n E)) =
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedDescentIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p f j)).hom.app
      (DerivedCategory.Q.obj
        ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ComplexShape.up ℤ) 0).obj E)) := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.compactCoefficientFrobeniusPlusIso, NatIso.ofComponents_hom_app, Functor.preimageIso_hom,
    Functor.map_preimage, Iso.app_hom]
  all_goals rfl

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

open WeilConjectures.TraceFormula.Glue (singleComp2Iso singleComp2_coh)

open WeilConjectures.TraceFormula.Glue.Native

set_option maxHeartbeats 400000

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n] {k : Type} [Field k] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p]
  {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : Y ⟶ X) [IsOpenImmersion j]
  (E : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

set_option backward.isDefEq.respectTransparency true

set_option backward.isDefEq.respectTransparency.types true


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSource_native_B :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p f j E) = ((WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackDerivedIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) (inv (WeilConjectures.Etale.tauSigma p f)) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p f j)).hom.app ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j)).mapDerivedCategory.obj (DerivedCategory.Q.obj ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ComplexShape.up ℤ) 0).obj E))) ≫ (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).mapDerivedCategory.map ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedDescentIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection f j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p f j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_projection p f j)).hom.app (DerivedCategory.Q.obj ((HomologicalComplex.single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) (ComplexShape.up ℤ) 0).obj E)))) := by
  have h2a := WeilConjectures.CurveTrace.Trace.Curve.compactSource_h2a n p f j E
  have h2b := WeilConjectures.CurveTrace.Trace.Curve.compactSource_h2b n p f j E
  unfold WeilConjectures.CurveTrace.Trace.Curve.compactSourceB
  erw [CategoryTheory.Functor.map_comp DerivedCategory.Plus.ι, h2a]
  exact congrArg _ (congrArg (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion f j) n).mapDerivedCategory.map h2b)

set_option Elab.async false in
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in

theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSource_assembly :
    DerivedCategory.Plus.ι.map
      ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f)))).map
          (DerivedCategory.Plus.ι.preimageIso (WeilConjectures.CurveTrace.Trace.Curve.compactSourceWD n f j E)).inv ≫
        WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p f j E ≫ (DerivedCategory.Plus.ι.preimageIso (WeilConjectures.CurveTrace.Trace.Curve.compactSourceWD n f j E)).hom) =
    DerivedCategory.Plus.ι.map
      ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f)))
            (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E))).hom ≫
        DerivedCategory.Plus.Q.map
          ((WeilConjectures.CurveTrace.Trace.singlePullIso n (inv (WeilConjectures.Etale.tauSigma p f))).hom ≫
            WeilConjectures.CurveTrace.Trace.singleBeta n (inv (WeilConjectures.Etale.tauSigma p f)) (WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p f j E))) := by
  exact WeilConjectures.TraceFormula.Glue.Native.plus_conjugation_readback (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f)))
    (WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n f j E) (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E)))
    (WeilConjectures.CurveTrace.Trace.Curve.compactSourceWD n f j E) (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p f j E) _ _ _
    (WeilConjectures.CurveTrace.Trace.Curve.compactSource_native_B n p f j E) (WeilConjectures.CurveTrace.Trace.Curve.compactSource_native_R n p f j E)
    (WeilConjectures.CurveTrace.Trace.Curve.compactSource_derived_conjugation n p f j E)


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSource_exists :
    ∃ w : WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n f j E ≅ DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E)),
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f)))).map w.inv ≫
          WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p f j E ≫ w.hom =
        (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p f)))
            (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient f j n E))).hom ≫
          DerivedCategory.Plus.Q.map ((WeilConjectures.CurveTrace.Trace.singlePullIso n (inv (WeilConjectures.Etale.tauSigma p f))).hom ≫
            WeilConjectures.CurveTrace.Trace.singleBeta n (inv (WeilConjectures.Etale.tauSigma p f)) (WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p f j E)) :=
  ⟨DerivedCategory.Plus.ι.preimageIso (WeilConjectures.CurveTrace.Trace.Curve.compactSourceWD n f j E),
    DerivedCategory.Plus.ι.map_injective (WeilConjectures.CurveTrace.Trace.Curve.compactSource_assembly n p f j E)⟩

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.conjugated_square {C : Type*} [Category* C] (F : C ⥤ C)
    {X X' Y Y' : C} (e : X ≅ Y) (e' : X' ≅ Y') (u : Y ≅ Y')
    (f : F.obj X ⟶ X) (g : F.obj X' ⟶ X')
    (b : F.obj Y ⟶ Y) (b' : F.obj Y' ⟶ Y')
    (H : F.map e.inv ≫ f ≫ e.hom = b)
    (H' : F.map e'.inv ≫ g ≫ e'.hom = b')
    (hu : F.map u.hom ≫ b' = b ≫ u.hom) :
    F.map (e ≪≫ u ≪≫ e'.symm).hom ≫ g = f ≫ (e ≪≫ u ≪≫ e'.symm).hom := by
  apply (cancel_mono e'.hom).1
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [H', hu, ← H]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc F e.hom e.inv,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable (n : ℕ) {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso_derived_frobenius {S T : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n} (e : S ≅ T)
    (βS : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).obj S ⟶ S)
    (βT : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).obj T ⟶ T)
    (he : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).map e.hom ≫ βT = βS ≫ e.hom) :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f)).map
        (DerivedCategory.Plus.Q.mapIso (WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso n e)).hom ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f) (WeilConjectures.CurveTrace.DerivedResolution.singlePlus T)).hom ≫
        DerivedCategory.Plus.Q.map ((WeilConjectures.CurveTrace.Trace.singlePullIso n f).hom ≫ WeilConjectures.CurveTrace.Trace.singleBeta n f βT) =
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f) (WeilConjectures.CurveTrace.DerivedResolution.singlePlus S)).hom ≫
        DerivedCategory.Plus.Q.map ((WeilConjectures.CurveTrace.Trace.singlePullIso n f).hom ≫ WeilConjectures.CurveTrace.Trace.singleBeta n f βS) ≫
          (DerivedCategory.Plus.Q.mapIso (WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso n e)).hom := by
  rw [Functor.mapIso_hom, reassoc_of% (WeilConjectures.CurveTrace.Trace.onComplexIso_naturality (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f)
    (WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso n e).hom), ← CategoryTheory.Functor.map_comp,
    WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso_frobenius n f e βS βT he]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

section Compact

variable [NeZero n]

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U V : Scheme.{0}} (c : X ⟶ Spec (.of κ))
  (j : U ⟶ X) [IsOpenImmersion j] (k : V ⟶ X) [IsOpenImmersion k]
  (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) (H : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves V n)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compact_iso_of_coefficient_square
    (e : WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient c j n G ≅ WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient c k n H)
    (he : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).map e.hom ≫ WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c k H =
      WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c j G ≫ e.hom) :
    ∃ E : WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.singlePlus n G) ≅ WeilConjectures.CurveTrace.Trace.compactSections n c k (WeilConjectures.CurveTrace.Trace.singlePlus n H),
      ∀ r : ℕ, WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n G) r ≫ E.hom =
        E.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p c k (WeilConjectures.CurveTrace.Trace.singlePlus n H) r := by
  obtain ⟨w, hw⟩ := WeilConjectures.CurveTrace.Trace.Curve.compactSource_exists n p c j G
  obtain ⟨w', hw'⟩ := WeilConjectures.CurveTrace.Trace.Curve.compactSource_exists n p c k H
  let u := DerivedCategory.Plus.Q.mapIso (WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso n e)
  let φ := w ≪≫ u ≪≫ w'.symm
  have hφ := WeilConjectures.CurveTrace.Trace.Curve.conjugated_square (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))))
    w w' u (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p c j G) (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p c k H) _ _ hw hw'
    (by simpa only [u, Category.assoc] using
      WeilConjectures.CurveTrace.Trace.Curve.coefficientSingleIso_derived_frobenius n (inv (WeilConjectures.Etale.tauSigma p c)) e _ _ he)
  refine ⟨DerivedCategory.Plus.ι.mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom c) n).mapIso φ), fun r => ?_⟩
  exact WeilConjectures.CurveTrace.Trace.compactFrobenius_transport n p c j k (WeilConjectures.CurveTrace.Trace.singlePlus n G) (WeilConjectures.CurveTrace.Trace.singlePlus n H) φ.hom hφ r

end Compact

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ] {X U V : Scheme.{0}}
  (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]
  (k : V ⟶ X) [IsOpenImmersion k] (n : ℕ) [NeZero n]
  (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) (H : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves V n)
  (p : ℕ) [Fact p.Prime] [CharP κ p]

theorem _root_.solution (E : (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j n).obj G ≅ (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek k n).obj H) :
    ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.singlePlus n G) ≅ WeilConjectures.CurveTrace.Trace.compactSections n c k (WeilConjectures.CurveTrace.Trace.singlePlus n H),
      ∀ r : ℕ, WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n G) r ≫ e.hom =
        e.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p c k (WeilConjectures.CurveTrace.Trace.singlePlus n H) r := by
  let π := pullback.fst c (WeilConjectures.Etale.toBase κ)
  let σ := inv (WeilConjectures.Etale.tauSigma p c)
  let P := WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ
  let e₁ := WeilConjectures.CurveTrace.Trace.Curve.compactPresentationIso c j n G
  let e₂ := WeilConjectures.CurveTrace.Trace.Curve.compactPresentationIso c k n H
  let u := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π).mapIso E
  let b₁ := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientDescentIso n π σ (WeilConjectures.CurveTrace.inverseTau_comp_projection p c)).hom.app
    ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek j n).obj G)
  let b₂ := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientDescentIso n π σ (WeilConjectures.CurveTrace.inverseTau_comp_projection p c)).hom.app
    ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek k n).obj H)
  have h₁ : P.map e₁.inv ≫ WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c j G ≫ e₁.hom = b₁ := by
    rw [← WeilConjectures.CurveTrace.Trace.Curve.compactPresentationIso_frobenius c j n G p,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂ : P.map e₂.inv ≫ WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c k H ≫ e₂.hom = b₂ := by
    rw [← WeilConjectures.CurveTrace.Trace.Curve.compactPresentationIso_frobenius c k n H p,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hu : P.map u.hom ≫ b₂ = b₁ ≫ u.hom := by
    exact (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientDescentIso n π σ (WeilConjectures.CurveTrace.inverseTau_comp_projection p c)).hom.naturality E.hom
  exact WeilConjectures.CurveTrace.Trace.Curve.compact_iso_of_coefficient_square n p c j k G H
    (e₁ ≪≫ u ≪≫ e₂.symm)
    (WeilConjectures.CurveTrace.Trace.Curve.conjugated_square P e₁ e₂ u _ _ b₁ b₂ h₁ h₂ hu)

end WeilConjectures.CurveTrace.Trace.Curve

end

end
