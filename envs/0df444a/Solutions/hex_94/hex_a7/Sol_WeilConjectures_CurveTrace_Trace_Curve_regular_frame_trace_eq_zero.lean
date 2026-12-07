-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.regular_frame_trace_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T18:02:49.393286+00:00
-- url     : https://prove2.me/submissions/21dfd7fb-98b2-4c6c-9f44-0cd0a5cc992f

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
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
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
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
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
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.QuotSMulTop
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_60.hex_d1.Def_WeilConjectures_CurveTrace_PerfectDescendedScalarChange
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_ee.hex_df.Def_WeilConjectures_CurveTrace_PerfectFree
import Definitions.hex_a3.hex_05.Def_WeilConjectures_CurveTrace_PerfectGeometricPerfectScalar
import Definitions.hex_35.hex_77.Def_WeilConjectures_CurveTrace_PerfectGeometricPerfectScalarPowers
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_da.hex_2d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarFinite
import Definitions.hex_d6.hex_5b.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitEpi
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
import Definitions.hex_00.hex_b1.Def_WeilConjectures_CurveTrace_PerfectGroupTraceSeparation
import Definitions.hex_b4.hex_55.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameCharacters
import Definitions.hex_52.hex_a3.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientCoordinate
import Definitions.hex_f7.hex_e6.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientDualBasis
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
import Definitions.hex_cd.hex_0c.Def_WeilConjectures_CurveTrace_PerfectZModGroupSemilinearMap
import Definitions.hex_4d.hex_b8.Def_WeilConjectures_CurveTrace_TraceCurveCancellation
import Definitions.hex_ce.hex_9e.Def_WeilConjectures_CurveTrace_TraceCurveRegular
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
import Theorems.hex_05.hex_7a.Thm_AlgebraicCurve_DivisorialWeilPairingData_pair_semilinearSmul
import Theorems.hex_38.hex_74.Thm_AlgebraicCurve_DivisorialWeilPairingData_perfect_of_divisible_coprime_of_isAlgClosed
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_55.hex_b8.Thm_AlgebraicCurve_Pic0_nonempty_divisorialWeilPairingData_of_isAlgClosed
import Theorems.hex_cf.hex_36.Thm_AlgebraicCurve_Pic0_trace_pow_torsion_eq_of_pushforwardAlong
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_3a.hex_95.Thm_AlgebraicCurve_exists_finiteDimensional_isSeparable_adjoin_of_constantFieldExtension_of_isAlgClosed
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_d5.hex_b5.Thm_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_3c.hex_4d.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_iso_pullback_germToFunctionField_eq_of_isAlgClosed
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
import Theorems.hex_7f.hex_12.Thm_AlgebraicGeometry_exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing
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
import Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular
import Theorems.hex_8a.hex_c7.Thm_WeilConjectures_CurveTrace_GroupScalarChange_groupScalarUnitSemilinear_eq_zero_iff
import Theorems.hex_b1.hex_5f.Thm_WeilConjectures_CurveTrace_Trace_Curve_groupTraceQuot_raised_reduction_eq_zero
import Theorems.hex_4a.hex_6b.Thm_WeilConjectures_CurveTrace_Twist_frame_twisted_trace_eq_zero
import Theorems.hex_4d.hex_7e.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopyEquiv
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.regularFree
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.termFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.termModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.termProjective

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}

lemma _root_.WeilConjectures.CurveTrace.hsTrace_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : WeilConjectures.CurveTrace.hsTrace f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, WeilConjectures.CurveTrace.hsTrace_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

lemma _root_.WeilConjectures.CurveTrace.altTrace_eq_sum (φ : C ⟶ C) (S : Finset ℤ) (hS : ∀ n ∉ S, Subsingleton (C.X n)) :
    WeilConjectures.CurveTrace.altTrace φ = ∑ n ∈ S, (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  by_contra h
  have := hS n h
  exact hn (show (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n = 0 by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n), smul_zero])

section Additivity

end Additivity

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.2.2.2 i hi

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) := by
  refine ⟨{0, 1, 2}, fun i hi => ?_⟩
  exact ModuleCat.subsingleton_of_isZero (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support c U R n hn i (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    omega))

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (S : Type) [CommRing S] (f : ZMod n →+* S)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfect_projective (i : ℤ) :
    Module.Projective (MonoidAlgebra S (WeilConjectures.CurveTrace.FrameCover.Group M))
      ((WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfectComplex c U R n hn S f).X i) := by
  haveI := WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn i
  exact WeilConjectures.CurveTrace.GroupScalarChange.complex_projective (ZMod n) S (WeilConjectures.CurveTrace.FrameCover.Group M) f
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) i

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfect_finite [Finite S] (i : ℤ) :
    Finite ((WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfectComplex c U R n hn S f).X i) := by
  haveI := WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn i
  exact WeilConjectures.CurveTrace.GroupScalarChange.complex_finite (ZMod n) S f (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) i

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open LinearMap Finsupp Module

namespace WeilConjectures.CurveTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma _root_.WeilConjectures.CurveTrace.DualBasis.rawTrace_ofBasis {ι : Type*} [Fintype ι] (b : Basis ι R M) (f : M →ₗ[R] M) :
    (WeilConjectures.CurveTrace.DualBasis.ofBasis b).rawTrace f = ∑ i, b.coord i (f (b i)) := rfl


theorem _root_.WeilConjectures.CurveTrace.hsTrace_eq_linearMap_trace [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace f) = LinearMap.trace R M f := by
  classical
  let b := Module.Free.chooseBasis R M
  have hraw : (WeilConjectures.CurveTrace.DualBasis.ofBasis b).rawTrace f = LinearMap.trace R M f := by
    rw [WeilConjectures.CurveTrace.DualBasis.rawTrace_ofBasis, LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
    simp_rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Basis.coord_apply]
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.DualBasis.ofBasis b), WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.traceQuotAddEquiv_mk, hraw]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

namespace WeilConjectures.CurveTrace.ScalarQuotientTrace

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (δ : R →+* S) (hδ : Function.Surjective δ)
  (u : M →ₛₗ[δ] N) (hu : Function.Surjective u)
  (m : ℕ) (hm : (m : S) = 0)
  (hker : ∀ x, u x = 0 → ∃ y : M, m • y = x)

include hδ hu m hm hker in
theorem _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.hsTrace_quotient [Module.Finite R M] [Module.Projective R M]
    [Module.Finite S N] [Module.Projective S N]
    (f : M →ₗ[R] M) (g : N →ₗ[S] N) (hfg : ∀ x, u (f x) = g (u x)) :
    WeilConjectures.CurveTrace.traceQuotMap δ (WeilConjectures.CurveTrace.hsTrace f) = WeilConjectures.CurveTrace.hsTrace g := by
  let b := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := R) (M := M)
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis b.toDualBasis,
    WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.ScalarQuotientTrace.reducedDualBasis δ hδ u hu m hm hker b.toDualBasis)]
  simp only [WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.DualBasis.rawTrace, WeilConjectures.CurveTrace.traceQuotMap_mk, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg WeilConjectures.CurveTrace.traceQuotMk
  dsimp only [WeilConjectures.CurveTrace.ScalarQuotientTrace.reducedDualBasis]
  rw [← hfg, WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate_apply]

end WeilConjectures.CurveTrace.ScalarQuotientTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) {G : Type} [Monoid G]
  {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
  [Module (MonoidAlgebra (ZMod n) G) P] [Module (MonoidAlgebra (ZMod m) G) Q]

namespace GroupScalarChange

variable (G) (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear_surjective :
    Function.Surjective (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N) := by
  change Function.Surjective ((WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G).app N).hom
  exact (AddCommGrpCat.epi_iff_surjective _).1 inferInstance

end GroupScalarChange

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]

theorem _root_.WeilConjectures.CurveTrace.zmodGroupRingReduction_surjective :
    Function.Surjective (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) := by
  have hc : Function.Surjective (ZMod.castHom h (ZMod m)) := by
    intro x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(z : ZMod n), map_intCast _ z⟩
  change Function.Surjective (MonoidAlgebra.map (M := G) (ZMod.castHom h (ZMod m)).toAddMonoidHom)
  exact MonoidAlgebra.map_surjective _ hc

namespace GroupScalarChange

variable [NeZero m] (P : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))
  [Finite P] [Module.Projective (MonoidAlgebra (ZMod n) G) P]

local instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite : Module.Finite (MonoidAlgebra (ZMod n) G) P :=
  Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite :
    Finite ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).obj P) :=
  WeilConjectures.CurveTrace.GroupScalarChange.finite_obj (ZMod n) (ZMod m) (ZMod.castHom h (ZMod m)) G P

local instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite :
    Module.Finite (MonoidAlgebra (ZMod m) G)
      ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).obj P) :=
  Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective :
    Module.Projective (MonoidAlgebra (ZMod m) G)
      ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).obj P) := by
  infer_instance

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.hsTrace_extendScalars (f : End P) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) (WeilConjectures.CurveTrace.hsTrace f.hom) =
      WeilConjectures.CurveTrace.hsTrace (((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).map f).hom) := by
  have hm : (m : MonoidAlgebra (ZMod m) G) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg
      (algebraMap (ZMod m) (MonoidAlgebra (ZMod m) G)) (ZMod.natCast_self m)
  apply WeilConjectures.CurveTrace.ScalarQuotientTrace.hsTrace_quotient
    (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m)))
    (WeilConjectures.CurveTrace.zmodGroupRingReduction_surjective h G) (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G P)
    (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear_surjective h G P) m hm
    (fun x hx => (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear_eq_zero_iff h G P x).1 hx)
  intro x
  exact ConcreteCategory.congr_hom ((WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G).naturality f) x

end GroupScalarChange

end WeilConjectures.CurveTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupScalarChange

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G] [NeZero m]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
  [∀ q, Finite (K.X q)] [∀ q, Module.Projective (MonoidAlgebra (ZMod n) G) (K.X q)]

local instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra (ZMod n) G) (K.X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra (ZMod m) G)
      ((WeilConjectures.CurveTrace.GroupScalarChange.complex (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) K).X q) := Module.Finite.of_finite

omit [NeZero m] [∀ q, Finite (K.X q)]
  [∀ q, Module.Projective (MonoidAlgebra (ZMod n) G) (K.X q)] in
theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.complex_isBounded (hK : WeilConjectures.CurveTrace.IsBounded K) :
    WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.GroupScalarChange.complex (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) K) := by
  obtain ⟨S, hS⟩ := hK
  exact ⟨S, fun q hq => ModuleCat.subsingleton_of_isZero
    ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).map_isZero
      ((ModuleCat.isZero_iff_subsingleton).2 (hS q hq)))⟩

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.degreeTrace_extendScalars (φ : End K) (q : ℤ) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) (WeilConjectures.CurveTrace.degTrace φ q) =
      WeilConjectures.CurveTrace.degTrace (WeilConjectures.CurveTrace.GroupScalarChange.complexMap (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) φ) q :=
  WeilConjectures.CurveTrace.GroupScalarChange.hsTrace_extendScalars h G (K.X q) (φ.f q)

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.altTrace_extendScalars (hK : WeilConjectures.CurveTrace.IsBounded K) (φ : End K) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) (WeilConjectures.CurveTrace.altTrace φ) =
      WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.GroupScalarChange.complexMap (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) φ) := by
  obtain ⟨S, hS⟩ := hK
  have hT (q : ℤ) (hq : q ∉ S) :
      Subsingleton ((WeilConjectures.CurveTrace.GroupScalarChange.complex (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) K).X q) :=
    ModuleCat.subsingleton_of_isZero
      ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).map_isZero
        ((ModuleCat.isZero_iff_subsingleton).2 (hS q hq)))
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum φ S hS,
    WeilConjectures.CurveTrace.altTrace_eq_sum (WeilConjectures.CurveTrace.GroupScalarChange.complexMap (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) φ) S hT]
  simp only [map_sum, map_zsmul, WeilConjectures.CurveTrace.GroupScalarChange.degreeTrace_extendScalars]

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.altTrace_extendScalars_pow (hK : WeilConjectures.CurveTrace.IsBounded K) (φ : End K) (r : ℕ) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) (WeilConjectures.CurveTrace.altTrace (φ ^ r)) =
      WeilConjectures.CurveTrace.altTrace ((End.of (WeilConjectures.CurveTrace.GroupScalarChange.complexMap (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) φ)) ^ r) := by
  have hp : WeilConjectures.CurveTrace.GroupScalarChange.complexMap (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) (φ ^ r) =
      (End.of (WeilConjectures.CurveTrace.GroupScalarChange.complexMap (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) φ)) ^ r :=
    (((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapEnd K).map_pow φ r
  exact (WeilConjectures.CurveTrace.GroupScalarChange.altTrace_extendScalars h G K hK (φ ^ r)).trans (congrArg WeilConjectures.CurveTrace.altTrace hp)

end WeilConjectures.CurveTrace.GroupScalarChange

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  {m n : ℕ} [NeZero n] [NeZero m] (hn : (n : k) ≠ 0) (hm : (m : k) ≠ 0) (h : m ∣ n)
  (p : ℕ) [Fact p.Prime] [CharP k p]

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite (q : ℤ) :
    Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R m hm).X q) := WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R m hm q

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite (q : ℤ) :
    Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m) ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R m hm).X q) :=
  Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective (q : ℤ) :
    Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m) ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R m hm).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R m hm q

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite (q : ℤ) :
    Finite ((WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfectComplex c U R n hn (ZMod m) (ZMod.castHom h (ZMod m))).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfect_finite c U R n hn (ZMod m) (ZMod.castHom h (ZMod m)) q

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite (q : ℤ) :
    Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)
      ((WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfectComplex c U R n hn (ZMod m) (ZMod.castHom h (ZMod m))).X q) :=
  Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective (q : ℤ) :
    Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)
      ((WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfectComplex c U R n hn (ZMod m) (ZMod.castHom h (ZMod m))).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.scalarChangedPerfect_projective c U R n hn (ZMod m) (ZMod.castHom h (ZMod m)) q

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.FrameShriek.geometricPerfectScalar_trace_pow (r : ℕ) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom (WeilConjectures.CurveTrace.FrameCover.Group M) (ZMod.castHom h (ZMod m)))
        (WeilConjectures.CurveTrace.altTrace ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p) ^ r)) =
      WeilConjectures.CurveTrace.altTrace ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R m hm p) ^ r) := by
  have ht := WeilConjectures.CurveTrace.GroupScalarChange.altTrace_extendScalars_pow h (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R n hn)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p) r
  exact ht.trans (WeilConjectures.CurveTrace.altTrace_eq_of_homotopyEquiv
    (WeilConjectures.CurveTrace.FrameShriek.geometricPerfectScalarEquiv c U R hn hm h)
    (WeilConjectures.CurveTrace.FrameShriek.geometricPerfectScalar_frobenius_pow c U R hn hm h p r).symm
    (WeilConjectures.CurveTrace.GroupScalarChange.complex_isBounded h (WeilConjectures.CurveTrace.FrameCover.Group M)
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R n hn))
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R m hm))

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
noncomputable section

open scoped BigOperators

namespace WeilConjectures.CurveTrace.GroupWeightedTrace

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

local instance _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree : Module.Free k (MonoidAlgebra k G) :=
  Module.Free.of_basis (MonoidAlgebra.basis G k)

local instance _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite : Module.Finite k (MonoidAlgebra k G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight (a : MonoidAlgebra k G) (g : G) :
    LinearMap.trace k (MonoidAlgebra k G)
      (LinearMap.mulLeftRight k (a, MonoidAlgebra.single g 1)) =
      ∑ h : G, a.coeff (h * g⁻¹ * h⁻¹) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    MonoidAlgebra.basis_apply, LinearMap.mulLeftRight_apply]
  change ((a * MonoidAlgebra.single h 1) * MonoidAlgebra.single g 1).coeff h = _
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one]

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.weightedRepresentationTrace_regular (a : MonoidAlgebra k G) (g : G) :
    WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k (MonoidAlgebra k G) (MonoidAlgebra k G)
      (LinearMap.mulRight (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) a =
      ∑ h : G, a.coeff (h * g⁻¹ * h⁻¹) := by
  change WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace
    (((LinearMap.mulRight (MonoidAlgebra k G) (MonoidAlgebra.single g 1)).restrictScalars k).comp
      (Algebra.lsmul k k (MonoidAlgebra k G) a))) = _
  rw [WeilConjectures.CurveTrace.hsTrace_eq_linearMap_trace]
  exact WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight k G a g

end WeilConjectures.CurveTrace.GroupWeightedTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

open scoped BigOperators

namespace WeilConjectures.CurveTrace.GroupWeightedTrace

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum_coeff (a : MonoidAlgebra k G) (g : G) :
    (WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum k G a).coeff g = ∑ h : G, a.coeff (h * g * h⁻¹) := by
  classical
  simp only [WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    one_mul, mul_one, inv_inv]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun h => by simp [mul_assoc])

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.traceQuotMk_centralSum (a : MonoidAlgebra k G) :
    WeilConjectures.CurveTrace.traceQuotMk (WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum k G a) = Fintype.card G • WeilConjectures.CurveTrace.traceQuotMk a := by
  classical
  rw [WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum, map_sum]
  have e (h : G) :
      WeilConjectures.CurveTrace.traceQuotMk (MonoidAlgebra.single h 1 * a * MonoidAlgebra.single h⁻¹ 1) =
        WeilConjectures.CurveTrace.traceQuotMk a := by
    rw [WeilConjectures.CurveTrace.traceQuotMk_mul_comm (MonoidAlgebra.single h 1 * a), ← mul_assoc,
      MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, one_mul]
  simp only [e, Finset.sum_const, Finset.card_univ]

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.card_smul_traceQuotMk_eq_zero_of_weighted_traces (a : MonoidAlgebra k G)
    (h : ∀ g : G, LinearMap.trace k (MonoidAlgebra k G)
      (LinearMap.mulLeftRight k (a, MonoidAlgebra.single g 1)) = 0) :
    Fintype.card G • WeilConjectures.CurveTrace.traceQuotMk a = 0 := by
  have e : WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum k G a = 0 := by
    ext g
    rw [WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum_coeff]
    simpa only [WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight, inv_inv, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h g⁻¹
  rw [← WeilConjectures.CurveTrace.GroupWeightedTrace.traceQuotMk_centralSum, e, map_zero]

end WeilConjectures.CurveTrace.GroupWeightedTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

@[simp] theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot_mk (g : G) (a : MonoidAlgebra k G) :
    WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot k G g (WeilConjectures.CurveTrace.traceQuotMk a) =
      LinearMap.trace k (MonoidAlgebra k G)
        (LinearMap.mulLeftRight k (a, MonoidAlgebra.single g 1)) :=
  (WeilConjectures.CurveTrace.GroupWeightedTrace.weightedRepresentationTrace_regular k G a g).trans
    (WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight k G a g).symm

end WeilConjectures.CurveTrace.IntegralFrameTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.Trace.Complex

variable {A H : Type} [CommRing A] [Group H] [Fintype H]


theorem _root_.WeilConjectures.CurveTrace.Trace.Complex.card_smul_eq_zero_of_weightedTraceQuot
    (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra A H))
    (hx : ∀ g : H, WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot A H g x = 0) :
    Fintype.card H • x = 0 := by
  induction x using Quotient.inductionOn with
  | h a =>
    apply WeilConjectures.CurveTrace.GroupWeightedTrace.card_smul_traceQuotMk_eq_zero_of_weighted_traces A H a
    intro g
    exact (WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot_mk A H g a).symm.trans (hx g)

end WeilConjectures.CurveTrace.Trace.Complex

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.raisedLevel_coprime (p d n : ℕ) [Fact p.Prime]
    (hd : d ≠ 0) (hn : n.Coprime p) : (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n).Coprime p := by
  exact hn.mul_left (Nat.coprime_ordCompl (Fact.out : p.Prime) hd).symm


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.weightedTraceQuot_raised_reduction_eq_zero
    (p n : ℕ) [Fact p.Prime] [NeZero n] (hn : n.Coprime p)
    (H : Type) [Group H] [Fintype H]
    (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p (Fintype.card H) n)) H))
    (hx : ∀ g : H,
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p (Fintype.card H) n)) H g x = 0) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom H
      (ZMod.castHom (dvd_mul_right n (ordCompl[p] (Fintype.card H))) (ZMod n))) x = 0 := by
  exact WeilConjectures.CurveTrace.Trace.Curve.groupTraceQuot_raised_reduction_eq_zero p (Fintype.card H) n
    (Nat.ne_of_gt Fintype.card_pos) hn H x
    (WeilConjectures.CurveTrace.Trace.Complex.card_smul_eq_zero_of_weightedTraceQuot x hx)

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency true

set_option backward.isDefEq.respectTransparency.types true

variable {κ : Type} [Field κ] [Finite κ] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0)

local instance _root_.WeilConjectures.CurveTrace.Trace.Curve.regularTermFinite (i : ℤ) :
    Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn i

local instance _root_.WeilConjectures.CurveTrace.Trace.Curve.regularTermModuleFinite (i : ℤ) :
    Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.Trace.Curve.regularTermProjective (i : ℤ) :
    Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn i


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.twisted_frame_trace_eq_zero
    (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) [NeZero r]
    (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c U.ι r)) :
    letI : Fintype (WeilConjectures.CurveTrace.FrameCover.Group M) := Fintype.ofFinite _
    ∀ g : WeilConjectures.CurveTrace.FrameCover.Group M,
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) g
        (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r)) = 0 :=
  WeilConjectures.CurveTrace.Twist.frame_twisted_trace_eq_zero c U R p n hn r hempty

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.scalarTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupScalarChange.groupTraceComplexTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceChangedProjective
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.geometricTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.regularTermFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.regularTermModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.Curve.regularTermProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)

theorem _root_.solution
    (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP κ p] (hcop : n.Coprime p)
    (r : ℕ) [NeZero r] (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c U.ι r)) :
    WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r) = 0 := by
  classical
  letI : Fintype (WeilConjectures.CurveTrace.FrameCover.Group M) := Fintype.ofFinite _
  let d := Fintype.card (WeilConjectures.CurveTrace.FrameCover.Group M)
  have hd : d ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  let m := WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n
  letI : NeZero m := ⟨Nat.mul_ne_zero (NeZero.ne n) (Nat.ordCompl_pos p hd).ne'⟩
  have hmcop : m.Coprime p := WeilConjectures.CurveTrace.Trace.Curve.raisedLevel_coprime p d n hd hcop
  have hm : (m : κ) ≠ 0 := by
    intro hz
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hmcop.symm)
      ((CharP.cast_eq_zero_iff κ p m).mp hz)
  have hzero := WeilConjectures.CurveTrace.Trace.Curve.weightedTraceQuot_raised_reduction_eq_zero p n hcop (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R m hm p ^ r))
    (WeilConjectures.CurveTrace.Trace.Curve.twisted_frame_trace_eq_zero c U R m hm p r hempty)
  have hread := WeilConjectures.CurveTrace.FrameShriek.geometricPerfectScalar_trace_pow c U R hm hn
    (dvd_mul_right n (ordCompl[p] d)) p r
  exact hread.symm.trans hzero

end WeilConjectures.CurveTrace.Trace.Curve

end

end
