-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.frame_twisted_trace_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T18:00:23.255672+00:00
-- url     : https://prove2.me/submissions/b6b31c75-5528-4061-a931-fc65a5dd5bfa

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
import Definitions.hex_80.hex_6c.Def_WeilConjectures_CurveTrace_LccCompactificationAction
import Definitions.hex_4d.hex_04.Def_WeilConjectures_CurveTrace_LccCompactificationSemilinear
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_60.hex_d1.Def_WeilConjectures_CurveTrace_PerfectDescendedScalarChange
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_a3.hex_05.Def_WeilConjectures_CurveTrace_PerfectGeometricPerfectScalar
import Definitions.hex_35.hex_77.Def_WeilConjectures_CurveTrace_PerfectGeometricPerfectScalarPowers
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_da.hex_2d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarFinite
import Definitions.hex_d6.hex_5b.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitEpi
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
import Definitions.hex_b4.hex_55.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameCharacters
import Definitions.hex_fe.hex_39.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameNativeWeighted
import Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
import Definitions.hex_52.hex_db.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameScalarComplex
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_52.hex_a3.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientCoordinate
import Definitions.hex_f7.hex_e6.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientDualBasis
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
import Definitions.hex_cd.hex_0c.Def_WeilConjectures_CurveTrace_PerfectZModGroupSemilinearMap
import Definitions.hex_e0.hex_85.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionCone
import Definitions.hex_c4.hex_e4.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceLevel
import Definitions.hex_18.hex_fd.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistLevelChange
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_be.hex_e2.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedAut
import Definitions.hex_6d.hex_70.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedBase
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_f9.hex_d5.Def_WeilConjectures_CurveTrace_TwistRootFrameAssembly
import Definitions.hex_96.hex_2b.Def_WeilConjectures_CurveTrace_TwistRootFrameExcision
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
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
import Theorems.hex_f1.hex_ce.Thm_WeilConjectures_CurveTrace_Balanced_rightRegular_weighted_trace
import Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular
import Theorems.hex_8a.hex_c7.Thm_WeilConjectures_CurveTrace_GroupScalarChange_groupScalarUnitSemilinear_eq_zero_iff
import Theorems.hex_7a.hex_75.Thm_WeilConjectures_CurveTrace_IntegralFrameTrace_weightedCoefficientCharacter_antipode
import Theorems.hex_21.hex_fb.Thm_WeilConjectures_CurveTrace_Trace_Curve_FinalScalar_weightedTraceQuot_map
import Theorems.hex_7e.hex_44.Thm_WeilConjectures_CurveTrace_Trace_Curve_FinalScalar_zmod_eq_zero_of_prime_power_reductions
import Theorems.hex_08.hex_89.Thm_WeilConjectures_CurveTrace_Twist_frame_return_fixed_card_eq
import Theorems.hex_33.hex_52.Thm_WeilConjectures_CurveTrace_Twist_frame_return_open_trace
import Theorems.hex_39.hex_41.Thm_WeilConjectures_CurveTrace_Twist_frame_weighted_trace_eq_zero_of_blocks
import Theorems.hex_4d.hex_7e.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopyEquiv
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.perfectGroupRingOppositeRingHomInvPair
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.perfectGroupRingOppositeRingHomInvPairSymm
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedGroupFintype
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.scalarComplexModule
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.scalarComplexTower
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.perfectParallelComponentsCurvesIsNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.groupFintype
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeFiniteBoundary
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.groupFintype
attribute [local instance] WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.assemblyNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.assemblyQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.assemblySmooth
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksBoundaryFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksComponentIntegral
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksComponentNonempty
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksSmooth
attribute [local instance] WeilConjectures.CurveTrace.Twist.rootExcisionComponentNonempty
attribute [local instance] WeilConjectures.CurveTrace.Twist.rootExcisionLevelNeZero
attribute [local instance] WeilConjectures.CurveTrace.Twist.rootExcisionNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.rootExcisionOpenFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.rootExcisionOpenProjective

section

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {U C : Scheme.{0}} [IsIntegral U] [IsIntegral C]
  (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ C) [IsOpenImmersion j]

theorem _root_.WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut_base (β : Aut (Spec (.of K))) (a : Aut U)
    (ha : a.hom ≫ j ≫ c = j ≫ c ≫ β.hom) :
    (WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut c j β a ha).hom ≫ c = c ≫ β.hom :=
  (WeilConjectures.CurveTrace.CurveExtension.exists_semilinear_iso c j β a ha).choose_spec.1

end WeilConjectures.CurveTrace.CurveExtension

end

end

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

open CategoryTheory MulOpposite

namespace WeilConjectures.CurveTrace.GroupRingOpposite

variable (R : Type) [CommRing R] (G : Type) [Group G]

variable (P : ModuleCat.{1} (MonoidAlgebra R G)) [Finite P]
  [Module.Projective (MonoidAlgebra R G) P]

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite : Module.Finite (MonoidAlgebra R G) P := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite : Finite ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).obj P) := WeilConjectures.CurveTrace.GroupRingOpposite.finite_right R G P

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite :
    Module.Finite (MonoidAlgebra R G)ᵐᵒᵖ ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).obj P) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective :
    Module.Projective (MonoidAlgebra R G)ᵐᵒᵖ ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).obj P) := WeilConjectures.CurveTrace.GroupRingOpposite.projective_right R G P

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.hsTrace_rightFunctor (f : End P) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.hsTrace f.hom) =
      WeilConjectures.CurveTrace.hsTrace (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).map f).hom) := by
  let e := WeilConjectures.CurveTrace.GroupRingOpposite.rightEquiv R G P
  apply WeilConjectures.CurveTrace.ScalarQuotientTrace.hsTrace_quotient (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom
    (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.surjective e.toLinearMap e.surjective 0 (by simp)
    (fun x hx => ⟨0, by
      have hx0 : x = 0 := e.injective (hx.trans e.map_zero.symm)
      simpa only [zero_nsmul] using hx0.symm⟩)
  intro x
  rfl

end WeilConjectures.CurveTrace.GroupRingOpposite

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupRingOpposite

variable (R : Type) [CommRing R] (G : Type) [Group G]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ)
  [∀ q, Finite (K.X q)] [∀ q, Module.Projective (MonoidAlgebra R G) (K.X q)]

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra R G) (K.X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite (q : ℤ) :
    Finite ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) :=
  WeilConjectures.CurveTrace.GroupRingOpposite.finite_right R G (K.X q)

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra R G)ᵐᵒᵖ
      ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective (q : ℤ) :
    Module.Projective (MonoidAlgebra R G)ᵐᵒᵖ
      ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) :=
  WeilConjectures.CurveTrace.GroupRingOpposite.projective_right R G (K.X q)

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.degreeTrace_rightFunctor (φ : End K) (q : ℤ) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.degTrace φ q) =
      WeilConjectures.CurveTrace.degTrace (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) q :=
  WeilConjectures.CurveTrace.GroupRingOpposite.hsTrace_rightFunctor R G (K.X q) (φ.f q)

theorem _root_.WeilConjectures.CurveTrace.GroupRingOpposite.altTrace_rightFunctor (hK : WeilConjectures.CurveTrace.IsBounded K) (φ : End K) :
    WeilConjectures.CurveTrace.traceQuotMap (WeilConjectures.CurveTrace.GroupRingOpposite.antipode R G).symm.toRingHom (WeilConjectures.CurveTrace.altTrace φ) =
      WeilConjectures.CurveTrace.altTrace (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  obtain ⟨S, hS⟩ := hK
  have hT (q : ℤ) (hq : q ∉ S) :
      Subsingleton ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X q) :=
    ModuleCat.subsingleton_of_isZero ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).map_isZero
      ((ModuleCat.isZero_iff_subsingleton).2 (hS q hq)))
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum φ S hS,
    WeilConjectures.CurveTrace.altTrace_eq_sum (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor R G).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) S hT]
  simp only [map_sum, map_zsmul, WeilConjectures.CurveTrace.GroupRingOpposite.degreeTrace_rightFunctor]

end WeilConjectures.CurveTrace.GroupRingOpposite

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k A : Type) [CommRing k] [Ring A] [Algebra k A]

variable (C : CochainComplex (ModuleCat.{1} Aᵐᵒᵖ) ℤ)
  [∀ q, Module.Finite Aᵐᵒᵖ (C.X q)] [∀ q, Module.Projective Aᵐᵒᵖ (C.X q)]
  [Module.Finite k A] [Module.Projective k A]


theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap_degTrace (φ : End C) (a : A) (q : ℤ) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.degTrace (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap k A φ a) q) =
      WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A A (LinearMap.mulRight A a) (WeilConjectures.CurveTrace.degTrace φ q) := by
  exact WeilConjectures.CurveTrace.Balanced.rightRegular_weighted_trace k A (C.X q) (φ.f q).hom a


theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap_altTrace (φ : End C) (a : A) (hC : WeilConjectures.CurveTrace.IsBounded C) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap k A φ a)) =
      WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A A (LinearMap.mulRight A a) (WeilConjectures.CurveTrace.altTrace φ) := by
  obtain ⟨S, hS⟩ := hC
  have hT : ∀ q ∉ S, Subsingleton ((WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex k A C).X q) := fun q hq => hS q hq
  rw [WeilConjectures.CurveTrace.altTrace_eq_sum (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap k A φ a) S hT, WeilConjectures.CurveTrace.altTrace_eq_sum φ S hS]
  simp only [map_sum, map_zsmul, WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap_degTrace]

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type) [CommRing k] [Group G] [Fintype G]
  (C : CochainComplex (ModuleCat.{1} (MonoidAlgebra k G)) ℤ)
  [∀ q, Finite (C.X q)] [∀ q, Module.Projective (MonoidAlgebra k G) (C.X q)]

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFree : Module.Free k (MonoidAlgebra k G) :=
  Module.Free.of_basis (MonoidAlgebra.basis G k)

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFinite : Module.Finite k (MonoidAlgebra k G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)


theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplex_weighted_trace (φ : End C) (g : G) (hC : WeilConjectures.CurveTrace.IsBounded C) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap k (MonoidAlgebra k G)
      (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).mapHomologicalComplex (.up ℤ)).map φ)
      (MonoidAlgebra.single g⁻¹ 1))) = WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot k G g (WeilConjectures.CurveTrace.altTrace φ) := by
  let F := (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).mapHomologicalComplex (.up ℤ)
  have hR : WeilConjectures.CurveTrace.IsBounded (F.obj C) := by
    obtain ⟨S, hS⟩ := hC
    exact ⟨S, fun q hq => hS q hq⟩
  have h := WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap_altTrace k (MonoidAlgebra k G) (F.obj C)
    (F.map φ) (MonoidAlgebra.single g⁻¹ 1) hR
  rw [← WeilConjectures.CurveTrace.GroupRingOpposite.altTrace_rightFunctor k G C hC φ] at h
  exact h.trans (WeilConjectures.CurveTrace.IntegralFrameTrace.weightedCoefficientCharacter_antipode k G g (WeilConjectures.CurveTrace.altTrace φ))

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFree
noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb


theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator_trace (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R n hn p g r)) =
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) g
        (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r)) :=
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplex_weighted_trace (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r) g
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R n hn)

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFree
noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace.Curve.FinalScalar

namespace WeilConjectures.CurveTrace.Trace.FinalTwist

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n m : ℕ) [NeZero n] [NeZero m]
  (hn : (n : k) ≠ 0) (hm : (m : k) ≠ 0) (hdiv : m ∣ n)
  (p : ℕ) [Fact p.Prime] [CharP k p]

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.targetFinite (q : ℤ) :
    Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R m hm).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R m hm q

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.targetModuleFinite (q : ℤ) :
    Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R m hm).X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.targetProjective (q : ℤ) :
    Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R m)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R m hm).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R m hm q


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.originalWeightedFrameTrace_change_level (r : ℕ) (g : WeilConjectures.CurveTrace.FrameCover.Group M) :
    ZMod.castHom hdiv (ZMod m)
      (WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) g
        (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r))) =
    WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod m) (WeilConjectures.CurveTrace.FrameCover.Group M) g
      (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R m hm p ^ r)) := by
  rw [WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.weightedTraceQuot_map (WeilConjectures.CurveTrace.FrameCover.Group M) (ZMod.castHom hdiv (ZMod m)),
    WeilConjectures.CurveTrace.FrameShriek.geometricPerfectScalar_trace_pow c U R hn hm hdiv p r]

include hn hdiv in

theorem _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.divisorLevel_ne_zero : (m : k) ≠ 0 := by
  intro hz
  obtain ⟨t, ht⟩ := hdiv
  apply hn
  rw [ht, Nat.cast_mul, hz, zero_mul]

end WeilConjectures.CurveTrace.Trace.FinalTwist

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFree
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetProjective
noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace.Curve.FinalScalar

open WeilConjectures.CurveTrace.Trace.FinalTwist

namespace WeilConjectures.CurveTrace.Trace.FinalMixedTrace

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (p : ℕ) [Fact p.Prime] [CharP k p]

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceFinite (q : ℤ) :
    Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn q

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceModuleFinite (q : ℤ) :
    Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X q) := Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceProjective (q : ℤ) :
    Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X q) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn q


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.original_weighted_zero_of_prime_power_zero (r : ℕ) (g : WeilConjectures.CurveTrace.FrameCover.Group M)
    (hprime : ∀ (ℓ ν : ℕ) (hℓ : ℓ.Prime) (hdiv : ℓ ^ (ν + 1) ∣ n),
      letI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
      let hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0 :=
        WeilConjectures.CurveTrace.Trace.FinalTwist.divisorLevel_ne_zero (k := k) n (ℓ ^ (ν + 1)) hn hdiv
      letI : ∀ q : ℤ, Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R (ℓ ^ (ν + 1)))
          ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R (ℓ ^ (ν + 1)) hm).X q) :=
        fun q => by
          letI : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R (ℓ ^ (ν + 1)) hm).X q) :=
            WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R (ℓ ^ (ν + 1)) hm q
          exact Module.Finite.of_finite
      letI : ∀ q : ℤ, Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R (ℓ ^ (ν + 1)))
          ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R (ℓ ^ (ν + 1)) hm).X q) :=
        fun q => WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R (ℓ ^ (ν + 1)) hm q
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.CurveTrace.FrameCover.Group M) g
        (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R (ℓ ^ (ν + 1)) hm p ^ r)) = 0) :
    WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) g
      (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r)) = 0 := by
  apply WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.zmod_eq_zero_of_prime_power_reductions n
  intro ℓ ν hℓ hdiv
  letI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  let hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0 :=
    WeilConjectures.CurveTrace.Trace.FinalTwist.divisorLevel_ne_zero (k := k) n (ℓ ^ (ν + 1)) hn hdiv
  have hchange := WeilConjectures.CurveTrace.Trace.FinalTwist.originalWeightedFrameTrace_change_level c U R n (ℓ ^ (ν + 1))
    hn hm hdiv p r g
  rw [hchange]
  exact hprime ℓ ν hℓ hdiv

end WeilConjectures.CurveTrace.Trace.FinalMixedTrace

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFree
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetProjective
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalMixedTrace

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
  WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

attribute [instance] WeilConjectures.CurveTrace.Twist.ComponentCompactification.integral WeilConjectures.CurveTrace.Twist.ComponentCompactification.proper
  WeilConjectures.CurveTrace.Twist.ComponentCompactification.smooth WeilConjectures.CurveTrace.Twist.ComponentCompactification.openImm WeilConjectures.CurveTrace.Twist.ComponentCompactification.finite

variable (e : ℕ) (he : Nat.card k = p ^ e)

theorem _root_.WeilConjectures.CurveTrace.Twist.componentReturn_hb (a : AddAut M) (r : ℕ)
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
    (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p a r) s = s) :
    (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he a r s hs).hom ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d =
      (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d ≫ (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r).hom :=
  WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut_base _ _ _ _ _

end WeilConjectures.CurveTrace.Twist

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
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceSourceFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupRingOpposite.oppositeComplexTraceTargetProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRegularFree
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalTwist.targetProjective
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceModuleFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.sourceProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalMixedTrace

open WeilConjectures.CurveTrace.Trace.FinalTwist

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
  WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

local instance _root_.WeilConjectures.CurveTrace.Twist.assemblyBoundaryFinite {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] :
    IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j

local instance _root_.WeilConjectures.CurveTrace.Twist.assemblyOpenFinite {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] (n : ℕ) [NeZero n]
    (hn : (n : AlgebraicClosure k) ≠ 0) (A : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) A]
    [Module.Projective (ZMod n) A] (q : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.constantOpenCocone (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn A).X q) :=
  WeilConjectures.CurveTrace.constantOpenCocone_finite _ d _ _ _ q

local instance _root_.WeilConjectures.CurveTrace.Twist.assemblyOpenProjective {C : Scheme.{0}} [IsIntegral C]
    (d : C ⟶ Spec (.of (AlgebraicClosure k))) [IsProper d] [SmoothOfRelativeDimension 1 d]
    {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y] (n : ℕ) [NeZero n]
    (hn : (n : AlgebraicClosure k) ≠ 0) (A : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) A]
    [Module.Projective (ZMod n) A] (q : ℤ) :
    Module.Projective (ZMod n)
      ((WeilConjectures.CurveTrace.constantOpenCocone (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn A).X q) :=
  WeilConjectures.CurveTrace.constantOpenCocone_projective _ d _ _ _ q


theorem _root_.WeilConjectures.CurveTrace.Twist.frame_weighted_trace_eq_zero_of_stable (e : ℕ) (he : Nat.card k = p ^ e)
    (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) [NeZero (ℓ ^ (ν + 1))]
    (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) [NeZero r]
    (hY : ∀ (a : AddAut M) (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))
      (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p a r) s = s)
      (C : Scheme.{0}) [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
      [IsProper d] [SmoothOfRelativeDimension 1 d]
      (j : (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme ⟶ C) [IsOpenImmersion j]
      (_ : j ≫ d = WeilConjectures.CurveTrace.ParallelComponents.frameComponentStructure (U.ι ≫ c) R s)
      (b : Aut C) (_ : b.hom ≫ d = d ≫ (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r).hom)
      (hopen : j ≫ b.hom = (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p a r s hs).hom ≫ j),
      haveI : Nonempty (WeilConjectures.CurveTrace.ParallelComponents.componentOpen s).toScheme :=
        (WeilConjectures.CurveTrace.ParallelComponents.frameComponent_integral (U.ι ≫ c) R s).nonempty
      letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeBoundaryFinite d j (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)
      letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeBoundaryProjective d j (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)
      WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction d j
        (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p a r s hs) b hopen (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) = 0) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r)) = 0 := by
  apply WeilConjectures.CurveTrace.Twist.frame_weighted_trace_eq_zero_of_blocks c U R p e he ℓ ν hℓp hm g r
  intro s hs
  exact hY g.toAdd s hs (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).hjd
    (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_hb c U R p e he g.toAdd r s hs)
    (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he g.toAdd r s hs)

include c in

theorem _root_.WeilConjectures.CurveTrace.Twist.prime_ne_char_of_level (ℓ ν : ℕ) (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0) : ℓ ≠ p := by
  rintro rfl
  exact hm (by rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero ν)])

theorem _root_.solution (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (r : ℕ) [NeZero r] (hempty : IsEmpty (WeilConjectures.CurveTrace.Trace.RatPt (κ := k) p c U.ι r)) :
    letI : Fintype (WeilConjectures.CurveTrace.FrameCover.Group M) := Fintype.ofFinite _
    ∀ g : WeilConjectures.CurveTrace.FrameCover.Group M,
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) g
        (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p ^ r)) = 0 := by
  letI : Fintype (WeilConjectures.CurveTrace.FrameCover.Group M) := Fintype.ofFinite _
  intro g
  obtain ⟨e, he⟩ : ∃ e : ℕ, Nat.card k = p ^ e := by
    letI := Fintype.ofFinite k
    obtain ⟨m, -, hm⟩ := FiniteField.card k p
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  apply WeilConjectures.CurveTrace.Trace.FinalMixedTrace.original_weighted_zero_of_prime_power_zero c U R n hn p r g
  intro ℓ ν hℓ hdiv
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0 := WeilConjectures.CurveTrace.Trace.FinalTwist.divisorLevel_ne_zero (k := k) n (ℓ ^ (ν + 1)) hn hdiv
  have hℓp : ℓ ≠ p := WeilConjectures.CurveTrace.Twist.prime_ne_char_of_level c p ℓ ν hm
  intro hm'
  rw [← WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator_trace c U R (ℓ ^ (ν + 1)) hm' p g r]
  apply WeilConjectures.CurveTrace.Twist.frame_weighted_trace_eq_zero_of_stable c U R p e he ℓ ν hℓp hm' g r
  intro a s hs C _ d _ _ j _ hjd b hb hopen
  rw [WeilConjectures.CurveTrace.Twist.frame_return_open_trace (U.ι ≫ c) R p e he a r hr s hs C d j hjd b hb hopen ℓ hℓp ν,
    WeilConjectures.CurveTrace.Twist.frame_return_fixed_card_eq c U R p e he a r hempty s hs C d j hjd b hb hopen, sub_self]

end WeilConjectures.CurveTrace.Twist

end

end
