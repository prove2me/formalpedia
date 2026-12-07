-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.compactNativeTensor_frobenius_of_coefficient_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:36:20.940777+00:00
-- url     : https://prove2.me/submissions/7059073c-606d-4624-ab91-48863a0b9bea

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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_b8.hex_30.Def_WeilConjectures_CurveTrace_LccFrameDualFunctionals
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_9a.hex_51.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy1
import Definitions.hex_04.hex_73.Def_WeilConjectures_CurveTrace_PerfectDescendedHom
import Definitions.hex_1c.hex_15.Def_WeilConjectures_CurveTrace_PerfectDescendedHomFrobeniusCoefficients
import Definitions.hex_5b.hex_32.Def_WeilConjectures_CurveTrace_PerfectDescendedTensor
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_37.hex_9c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclicUnit
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_58.hex_72.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackAcyclic
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_be.hex_5f.Def_WeilConjectures_CurveTrace_PerfectGroupAlgebraInjective
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
import Definitions.hex_81.hex_45.Def_WeilConjectures_CurveTrace_TraceCoefficientDerivedPullback
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_9c.hex_3f.Def_WeilConjectures_CurveTrace_TraceCurveNativeCompact
import Definitions.hex_1f.hex_c9.Def_WeilConjectures_CurveTrace_TraceCurveNativeFrobenius
import Definitions.hex_0b.hex_33.Def_WeilConjectures_CurveTrace_TraceCurveNativePerfectFrobenius
import Definitions.hex_87.hex_da.Def_WeilConjectures_CurveTrace_TraceCurveNativePullback
import Definitions.hex_9e.hex_9d.Def_WeilConjectures_CurveTrace_TraceCurveNativeResolution
import Definitions.hex_27.hex_38.Def_WeilConjectures_CurveTrace_TraceCurveNativeSections
import Definitions.hex_96.hex_a5.Def_WeilConjectures_CurveTrace_TraceCurveNativeSingleFrobeniusData
import Definitions.hex_ce.hex_8a.Def_WeilConjectures_CurveTrace_TraceCurveNativeTensorFrobenius
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_7a.hex_35.Def_WeilConjectures_CurveTrace_TraceDerivedDescent
import Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
import Definitions.hex_23.hex_30.Def_WeilConjectures_CurveTrace_TraceFrobeniusCompactAction
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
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
import Theorems.hex_24.hex_09.Thm_WeilConjectures_CurveTrace_FiniteHom_Native_resolutionPullCoefficient_augmentation
import Theorems.hex_bb.hex_53.Thm_WeilConjectures_CurveTrace_Trace_Curve_augmentation_coefficient_iso_square
import Theorems.hex_d6.hex_cd.Thm_WeilConjectures_CurveTrace_Trace_Curve_augmentation_frobenius_hb
import Theorems.hex_fc.hex_36.Thm_WeilConjectures_CurveTrace_Trace_Curve_compactSource_derived_conjugation
import Theorems.hex_a4.hex_6c.Thm_WeilConjectures_CurveTrace_Trace_Curve_compactSource_native_R
import Theorems.hex_b1.hex_93.Thm_WeilConjectures_CurveTrace_Trace_Curve_frameSectionsPerfectTensorIso_frobenius
import Theorems.hex_80.hex_bb.Thm_WeilConjectures_CurveTrace_Trace_nativeFrobenius_acyclic
import Theorems.hex_26.hex_c7.Thm_WeilConjectures_TraceFormula_Glue_singleComp2_coh
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.FiniteHom.Native

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0)

include hA

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

lemma _root_.WeilConjectures.CurveTrace.FiniteHom.Native.augmentation_forget :
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.FiniteHom.Native.augmentation σ A n hA).hom = WeilConjectures.CurveTrace.FiniteHom.Native.augmentationAb σ A n hA :=
  ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map_preimage _

variable [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n A.V hA A.ρ))

include hi in

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.augmentation_quasiIso : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.Native.augmentation σ A n hA).hom := by
  rw [← WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_quasiIso_iff X n, WeilConjectures.CurveTrace.FiniteHom.Native.augmentation_forget]
  have : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A) := WeilConjectures.CurveTrace.FiniteHom.augmentation_quasiIso σ A n hA hi
  have : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom := by
    change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)
      0 (0 : ℤ) rfl).inv ≫ extendMap (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A) ComplexShape.embeddingUpNat)
    infer_instance
  unfold WeilConjectures.CurveTrace.FiniteHom.Native.augmentationAb
  infer_instance


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.resolution_acyclic (q : ℤ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf X)
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA).obj.X q)) :=
  WeilConjectures.CurveTrace.FiniteHom.extendedResolution_acyclic σ A q


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.sections_unit_isIso :
    IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections X n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA))) := by
  letI : (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA).obj.IsStrictlyGE 0 := by
    change (WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA).IsStrictlyGE 0
    infer_instance
  exact WeilConjectures.CurveTrace.CoefficientComplex.nativeSections_unit_isIso_of_underlying_acyclic X n (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA) 0
    (WeilConjectures.CurveTrace.FiniteHom.Native.resolution_acyclic σ A n hA)

end WeilConjectures.CurveTrace.FiniteHom.Native

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom.Native

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

open WeilConjectures.CurveTrace.Trace

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)
  (t : ((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A ⟶ A)
  (n : ℕ) (hA : n • 𝟙 A.V = 0)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [Finite (MonoidAlgebra (ZMod n) G)]

local instance _root_.WeilConjectures.CurveTrace.FiniteHom.Native.finiteHomResolutionSectionsUnit :
    IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA))) :=
  WeilConjectures.CurveTrace.FiniteHom.Native.sections_unit_isIso σ A n hA


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.pulled_resolution_sections_unit_isIso :
    IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).mapCochainComplexPlus.obj (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA)))) := by
  letI : ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA)).obj.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA) 0 q hq)
  refine WeilConjectures.CurveTrace.CoefficientComplex.nativeSections_unit_isIso_of_underlying_acyclic Y n _ 0 fun q ↦ ?_
  exact WeilConjectures.CurveTrace.Trace.isExtAcyclic_of_iso ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n f).app _).symm
    (WeilConjectures.CurveTrace.Godement.pullback_extAcyclic f (WeilConjectures.CurveTrace.FiniteHom.Native.resolution_acyclic σ A n hA q))


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.strictNativeSections_derived_of_compatibility
    {D : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)}
    (w : D ≅ DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA))
    (b : (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f)).obj D ⟶ D)
    (hb : (WeilConjectures.CurveTrace.CompactFrobenius.pullbackPlusHomotopyIso n f).hom.app
        ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA)) ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f)).map w.inv ≫ b ≫ w.hom =
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPullCoefficient f σ A A t n hA hA))) :
    ((WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n f).hom.app D ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections Y n).map b) ≫ (WeilConjectures.CurveTrace.Trace.acyclicVia n w).hom =
      (WeilConjectures.CurveTrace.Trace.acyclicVia n w).hom ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (WeilConjectures.CurveTrace.FiniteHom.Native.strictNativeSectionsPullbackCoefficient f σ A t n hA)) := by
  letI := WeilConjectures.CurveTrace.FiniteHom.Native.sections_unit_isIso σ A n hA
  letI := WeilConjectures.CurveTrace.FiniteHom.Native.pulled_resolution_sections_unit_isIso f σ A n hA
  exact WeilConjectures.CurveTrace.Trace.nativeFrobenius_acyclic n f w (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPullCoefficient f σ A A t n hA hA) b hb

section DerivedCompatibility

end DerivedCompatibility

end WeilConjectures.CurveTrace.FiniteHom.Native

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FiniteHom.Native.finiteHomResolutionSectionsUnit
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

section FrobTotal

open CategoryTheory.Abelian

section DescGeneric

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) (E : B ⥤ B) [F.Additive] [E.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (δ : F ⋙ E ≅ F)

include δ

end DescGeneric

section TotalGeneric

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
  (Fq : A ⥤ A') (E : A' ⥤ A') (S : A' ⥤ B) (G : B ⥤ B)
  [Fq.Additive] [E.Additive] [S.Additive] [G.Additive]
  [PreservesFiniteLimits Fq] [PreservesFiniteColimits Fq]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (δ : Fq ⋙ E ≅ Fq) (β : S ⋙ G ≅ E ⋙ S)

include δ β

end TotalGeneric


@[reassoc]
lemma _root_.WeilConjectures.CurveTrace.Trace.plusQh_quotientCompQhIso {K L : CochainComplex.Plus (ModuleCat.{1} (ZMod n))} (g : K ⟶ L) :
    DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map g)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app L.obj =
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app K.obj ≫
      DerivedCategory.Q.map g.hom := by
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g.hom) ≫
      (DerivedCategory.quotientCompQhIso _).hom.app L.obj = _
  rw [DerivedCategory.quotientCompQhIso_hom_naturality]

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FiniteHom.Native.finiteHomResolutionSectionsUnit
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


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.compactSourceFrob_eq :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p f j (WeilConjectures.CurveTrace.Trace.singlePlus n E) =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n (inv (WeilConjectures.Etale.tauSigma p f))).hom.app (WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n f j E) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom f) n).map (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p f j E) := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius, WeilConjectures.CurveTrace.CompactFrobenius.compactActionFromCoefficient,
    WeilConjectures.CurveTrace.CompactFrobenius.nativeCompactSectionsPullbackIso, WeilConjectures.CurveTrace.Trace.Curve.compactSourceB, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Category.id_comp, Category.assoc, Functor.map_comp, WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections,
    Functor.comp_map, Iso.app_hom]
  all_goals rfl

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

attribute [local instance] WeilConjectures.CurveTrace.FiniteHom.Native.finiteHomResolutionSectionsUnit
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

attribute [local instance] WeilConjectures.CurveTrace.FiniteHom.Native.finiteHomResolutionSectionsUnit
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option maxHeartbeats 400000

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of κ))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) [Nonempty U.toScheme]
  (n : ℕ) [NeZero n] (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U.toScheme n)
  {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor U.toScheme n).obj G) M)
  (hn : (n : κ) ≠ 0) (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

theorem _root_.solution
    (he : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).map
        (WeilConjectures.CurveTrace.Trace.Curve.compactFiniteHomCoefficientIso c U n G R).hom ≫
      WeilConjectures.CurveTrace.FiniteHom.Native.pullCoefficient (inv (WeilConjectures.Etale.tauSigma p c))
        (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M)
          (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed U.toScheme n G)))
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n)
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n)
        (WeilConjectures.CurveTrace.FrameShriek.descendedRegularFrobeniusCoefficient c U R n p) n
        (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n))
        (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n)) =
      WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c U.ι G ≫ (WeilConjectures.CurveTrace.Trace.Curve.compactFiniteHomCoefficientIso c U n G R).hom) :
    ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n c U.ι (WeilConjectures.CurveTrace.Trace.singlePlus n G) ≅
        DerivedCategory.Q.obj (WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn
          (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed U.toScheme n G))),
      WeilConjectures.CurveTrace.Trace.compactFrobenius n p c U.ι (WeilConjectures.CurveTrace.Trace.singlePlus n G) 1 ≫ e.hom =
        e.hom ≫ DerivedCategory.Q.map (WeilConjectures.CurveTrace.FrameShriek.descendedTensorFrobenius c U R n hn
          (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed U.toScheme n G)) p) := by
  let Q := WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed U.toScheme n G)
  let A := WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n
  let hA := WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n (WeilConjectures.CurveTrace.FrameShriek.killed U R n)
  let σ := WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q
  let f := inv (WeilConjectures.Etale.tauSigma p c)
  let t := WeilConjectures.CurveTrace.FrameShriek.descendedRegularFrobeniusCoefficient c U R n p
  let K := WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA
  let s := WeilConjectures.CurveTrace.FiniteHom.Native.augmentation σ A n hA
  let θ := WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPullCoefficient f σ A A t n hA hA
  let β := WeilConjectures.CurveTrace.FiniteHom.Native.pullCoefficient f σ A A t n hA hA
  let eJ := WeilConjectures.CurveTrace.Trace.Curve.compactFiniteHomCoefficientIso c U n G R
  let sJ : WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.Trace.Curve.compactSingleCoefficient c U.ι n G) ⟶ K :=
    (ObjectProperty.homMk ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom c) n) 0).map eJ.hom)) ≫ s
  letI : QuasiIso s.hom := WeilConjectures.CurveTrace.FiniteHom.Native.augmentation_quasiIso σ A n hA
    (fun x => WeilConjectures.CurveTrace.FrameShriek.injective_pullback_fibre U R n (pullback.fst c (WeilConjectures.Etale.toBase κ)) (WeilConjectures.Etale.geomPt (WeilConjectures.Etale.geom c) x))
  letI : QuasiIso sJ.hom := by
    change QuasiIso (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom c) n) 0).map eJ.hom) ≫ s.hom)
    infer_instance
  have hsJ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).mapCochainComplexPlus.map sJ ≫ θ =
      (WeilConjectures.CurveTrace.Trace.singlePullIso n f).hom ≫ WeilConjectures.CurveTrace.Trace.singleBeta n f (WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c U.ι G) ≫ sJ := by
    apply ObjectProperty.hom_ext
    exact WeilConjectures.CurveTrace.Trace.Curve.augmentation_coefficient_iso_square n f eJ s.hom θ.hom β
      (WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c U.ι G) he
      (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPullCoefficient_augmentation f σ A A t n hA hA)
  obtain ⟨w₀, H⟩ := WeilConjectures.CurveTrace.Trace.Curve.compactSource_exists n p c U.ι G
  let w := w₀ ≪≫ WeilConjectures.CurveTrace.DerivedResolution.resolutionDerivedIso K sJ
  letI := WeilConjectures.CurveTrace.FiniteHom.Native.sections_unit_isIso σ A n hA
  let eΓ := WeilConjectures.CurveTrace.Trace.acyclicVia n w
  have hb := WeilConjectures.CurveTrace.Trace.Curve.augmentation_frobenius_hb n f K sJ θ (WeilConjectures.CurveTrace.Trace.Curve.compactSourceBeta n p c U.ι G) hsJ w₀
    (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p c U.ι G) H
  have h0 := WeilConjectures.CurveTrace.FiniteHom.Native.strictNativeSections_derived_of_compatibility
    f σ A t n hA w (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p c U.ι G) hb
  let a := (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n f).hom.app (WeilConjectures.CurveTrace.Trace.Curve.compactSourceA n c U.ι G) ≫
    (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom c) n).map (WeilConjectures.CurveTrace.Trace.Curve.compactSourceB n p c U.ι G)
  let qΓ := (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).app (WeilConjectures.CurveTrace.Trace.Curve.frameSections c U R n Q)
  have h0' := congrArg (fun z => DerivedCategory.Plus.ι.map z) h0
  simp only [CategoryTheory.Functor.map_comp] at h0'
  have hΓ : DerivedCategory.Plus.ι.map a ≫
        (DerivedCategory.Plus.ι.mapIso eΓ ≪≫ qΓ).hom =
      (DerivedCategory.Plus.ι.mapIso eΓ ≪≫ qΓ).hom ≫
        DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.Curve.frameSectionsNativeFrobenius c U R n Q p) := by
    change (DerivedCategory.Plus.ι.map a) ≫ (DerivedCategory.Plus.ι.map eΓ.hom ≫ qΓ.hom) = _
    dsimp only [a]
    rw [CategoryTheory.Functor.map_comp]
    erw [← Category.assoc, h0', Category.assoc, WeilConjectures.CurveTrace.Trace.plusQh_quotientCompQhIso n, ← Category.assoc]
    rfl
  refine ⟨(DerivedCategory.Plus.ι.mapIso eΓ ≪≫ qΓ) ≪≫
    WeilConjectures.CurveTrace.Trace.Curve.frameSectionsPerfectTensorIso c U R n hn Q, ?_⟩
  change WeilConjectures.CurveTrace.Trace.compactFrobenius n p c U.ι (WeilConjectures.CurveTrace.Trace.singlePlus n G) 1 ≫
    ((DerivedCategory.Plus.ι.mapIso eΓ ≪≫ qΓ).hom ≫
      (WeilConjectures.CurveTrace.Trace.Curve.frameSectionsPerfectTensorIso c U R n hn Q).hom) = _
  have ha : WeilConjectures.CurveTrace.Trace.compactFrobenius n p c U.ι (WeilConjectures.CurveTrace.Trace.singlePlus n G) 1 = DerivedCategory.Plus.ι.map a := by
    simp only [WeilConjectures.CurveTrace.Trace.compactFrobenius, pow_one]
    exact congrArg (fun z => DerivedCategory.Plus.ι.map z) (WeilConjectures.CurveTrace.Trace.Curve.compactSourceFrob_eq n p c U.ι G)
  rw [ha, ← Category.assoc, hΓ, Category.assoc,
    WeilConjectures.CurveTrace.Trace.Curve.frameSectionsPerfectTensorIso_frobenius c U R n hn Q p, ← Category.assoc]
  rfl

end WeilConjectures.CurveTrace.Trace.Curve

end

end
