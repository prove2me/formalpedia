-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.glueTraceHyp_of_levelComparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T19:17:09.533499+00:00
-- url     : https://prove2.me/submissions/7d14dae1-0b59-4a0c-bb95-ccd813de6b74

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
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.CochainComplexPlus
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
import Mathlib.Algebra.Homology.TotalComplexShift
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
import Mathlib.AlgebraicGeometry.AffineSpace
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
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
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
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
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
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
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
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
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
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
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
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9f.hex_93.Def_FiniteFields_FiniteField_Extension
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_1f.hex_32.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforwardHeavy
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_3f.hex_fc.Def_WeilConjectures_TraceFormula_GlueCtfClosed
import Definitions.hex_b8.hex_ee.Def_WeilConjectures_TraceFormula_GlueDefs
import Definitions.hex_ec.hex_d6.Def_WeilConjectures_TraceFormula_GlueFibration
import Definitions.hex_6a.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfBC
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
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
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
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
import Theorems.hex_dc.hex_37.Thm_WeilConjectures_CurveTrace_CompactFrobenius_nativeOriginalCompactFrobenius_naturality
import Theorems.hex_f9.hex_c0.Thm_WeilConjectures_CurveTrace_Trace_IsCtf_pullback
import Theorems.hex_d0.hex_34.Thm_WeilConjectures_CurveTrace_Trace_compactTrace_point_constSheaf
import Theorems.hex_d8.hex_f0.Thm_WeilConjectures_CurveTrace_Trace_finsum_const_eq_natCard_smul
import Theorems.hex_16.hex_c1.Thm_WeilConjectures_CurveTrace_Trace_isCtf_singlePlus
import Theorems.hex_b7.hex_4a.Thm_WeilConjectures_CurveTrace_Trace_traceIdentityAt_finite_sheaf
import Theorems.hex_99.hex_d4.Thm_WeilConjectures_CurveTrace_Trace_traceIdentityAt_of_sheaves
import Theorems.hex_f0.hex_de.Thm_WeilConjectures_TraceFormula_Additivity_perfectTrace_unique
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp
import Theorems.hex_b5.hex_99.Thm_WeilConjectures_TraceFormula_Glue_coefPush_fibre
import Theorems.hex_a5.hex_0b.Thm_WeilConjectures_TraceFormula_Glue_compactComparable_RfShriek
import Theorems.hex_2f.hex_95.Thm_WeilConjectures_TraceFormula_Glue_derivedBaseChangeIso_of_isIso
import Theorems.hex_ee.hex_3f.Thm_WeilConjectures_TraceFormula_Glue_fixedPointTrace_fibres_aux
import Theorems.hex_67.hex_93.Thm_WeilConjectures_TraceFormula_Glue_isCtf_nativeDerivedShriekPlus_id
import Theorems.hex_9e.hex_43.Thm_WeilConjectures_TraceFormula_Glue_isCtf_of_iso_mapDerived
import Theorems.hex_a4.hex_da.Thm_WeilConjectures_TraceFormula_Glue_isIso_of_geomPt_fibers
import Theorems.hex_e2.hex_a0.Thm_WeilConjectures_TraceFormula_Glue_isIso_stalk_derivedBaseChangeLambda_single_finite
import Theorems.hex_ee.hex_58.Thm_WeilConjectures_TraceFormula_Glue_isProjectiveOver_of_locallyProjective
import Theorems.hex_93.hex_46.Thm_WeilConjectures_TraceFormula_Glue_locallyProjective_pullback_snd_point
import Theorems.hex_8c.hex_60.Thm_WeilConjectures_TraceFormula_Glue_rhoIso_of_single
import Theorems.hex_04.hex_9a.Thm_WeilConjectures_TraceFormula_Glue_traceIdentityAt_projectiveSpace
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.flatStalks_fibre_additive
attribute [local instance] WeilConjectures.TraceFormula.Glue.pointFibreAdditiveCtfClosed

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

universe u v

section Algebra

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]

theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    (h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ (WeilConjectures.CurveTrace.Trace.derivedTrace A φ) := by
  classical
  rw [WeilConjectures.CurveTrace.Trace.derivedTrace, dif_pos h]
  exact h.choose_spec


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.of_iso {A B : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) {t : WeilConjectures.CurveTrace.TraceQuot (R := R)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := by
  obtain ⟨P, h₁, h₂, hP, e', c, hc, rfl⟩ := h
  refine ⟨P, h₁, h₂, hP, e' ≪≫ e, c, ?_, rfl⟩
  simp only [Iso.trans_hom, ← Category.assoc, hc]
  simp only [Category.assoc, he]

end Algebra

section Unique

variable {R : Type u} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    {t t' : WeilConjectures.CurveTrace.TraceQuot (R := R)} (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) (h' : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t') :
    t = t' := by
  obtain ⟨P, _, _, hP, e, c, hc, rfl⟩ := h
  obtain ⟨P', _, _, hP', e', c', hc', rfl⟩ := h'
  refine WeilConjectures.TraceFormula.Additivity.perfectTrace_unique hP hP' (e ≪≫ e'.symm) c c' ?_
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hc]
  simp only [Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, hc', Iso.inv_hom_id_assoc]

theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.derivedTrace_eq {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    {t : WeilConjectures.CurveTrace.TraceQuot (R := R)} (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.derivedTrace A φ = t :=
  (WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace ⟨t, h⟩).unique h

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

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

section Iso

variable {R : Type} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso {A B : DerivedCategory (ModuleCat.{1} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) : WeilConjectures.CurveTrace.Trace.derivedTrace A φ = WeilConjectures.CurveTrace.Trace.derivedTrace B ψ := by
  classical
  have he' : ψ ≫ e.symm.hom = e.symm.hom ≫ φ := by
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  by_cases h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t
  · obtain ⟨t, ht⟩ := h
    rw [ht.derivedTrace_eq, (ht.of_iso e he).derivedTrace_eq]
  · have h' : ¬ ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := fun ⟨t, ht⟩ ↦ h ⟨t, ht.of_iso e.symm he'⟩
    rw [WeilConjectures.CurveTrace.Trace.derivedTrace, WeilConjectures.CurveTrace.Trace.derivedTrace, dif_neg h, dif_neg h']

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

theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ) :
    WeilConjectures.CurveTrace.Trace.compactTrace n p c j K r = WeilConjectures.CurveTrace.Trace.compactTrace n p c j L r :=
  WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)

end IsoK

section ExactDerived

universe u₁ u₂ u₃ v₁ v₂ v₃

end ExactDerived

section Triangle

end Triangle

section OpenClosed

section Points

end Points

end OpenClosed

section Terms

end Terms

section Sheaves

end Sheaves

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudePointStrict

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

end ClaudePointStrict

section ClaudeSectionIso

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeSectionIso

section ClaudeLevelConst

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeLevelConst

section ClaudePointConst

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_point_const {κ' : Type} [Field κ'] [Finite κ'] [CharP κ' p] {U : Scheme.{0}}
    (x : Spec (.of κ') ⟶ U) :
    WeilConjectures.CurveTrace.Trace.compactTrace n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ')))
      ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n x)).obj (WeilConjectures.CurveTrace.Trace.constPlus n U)) 1 =
      WeilConjectures.CurveTrace.traceQuotMk 1 := by
  rw [WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ'))) (WeilConjectures.CurveTrace.Trace.pointConstPlusIso n x) 1]
  exact WeilConjectures.CurveTrace.Trace.compactTrace_point_constSheaf n p

end ClaudePointConst

local instance _root_.WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint {T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).Additive :=
  Functor.additive_of_preserves_binary_products _

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.flatStalks_of_iso {X : Scheme.{0}} {F G : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (e : F ≅ G)
    (hF : n • 𝟙 F = 0) (hG : n • 𝟙 G = 0) (h : WeilConjectures.CurveTrace.FlatStalks F n hF) : WeilConjectures.CurveTrace.FlatStalks G n hG := by
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let B : Ab.{1} := (WeilConjectures.Etale.sf Φ).obj F
  let D : Ab.{1} := (WeilConjectures.Etale.sf Φ).obj G
  let _ := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf Φ) n F hF)
  let _ := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n D (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf Φ) n G hG)
  have : Module.Flat (ZMod n) B := h Ω s
  let a : B ≃+ D := ((WeilConjectures.Etale.sf Φ).mapIso e).addCommGroupIsoToAddEquiv
  let l : B ≃ₗ[ZMod n] D := { toAddEquiv := a, map_smul' := ZMod.map_smul a.toAddMonoidHom }
  exact Module.Flat.of_linearEquiv l.symm


theorem _root_.WeilConjectures.CurveTrace.Trace.isCtf_constPlus (X : Scheme.{0}) [IsNoetherian X] : WeilConjectures.CurveTrace.Trace.IsCtf n (WeilConjectures.CurveTrace.Trace.constPlus n X) := by
  let M := ModuleCat.of (ZMod n) (ULift.{1} (ZMod n))
  let e := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.inverseForgetIso n).app
    (⟨WeilConjectures.Etale.const X (AddCommGrpCat.of M), WeilConjectures.CurveTrace.constantModuleKilled n M X⟩ : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.StrictSheaves X n)
  refine WeilConjectures.CurveTrace.Trace.isCtf_singlePlus n (WeilConjectures.CurveTrace.Trace.constSheaf n X) ?_ ?_
  · exact (FiniteFields.Etale.isConstructibleTorsion_iso e).mpr (WeilConjectures.Etale.isConstructibleTorsion_constant X _)
  · exact WeilConjectures.CurveTrace.Trace.flatStalks_of_iso n e.symm _ _ (WeilConjectures.CurveTrace.constantModule_flatStalks n M)


theorem _root_.WeilConjectures.CurveTrace.Trace.fixedPointTrace_const {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X)
    [IsOpenImmersion j] (r : ℕ) [NeZero r] :
    WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j (WeilConjectures.CurveTrace.Trace.constPlus n U) r =
      Nat.card (WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) • WeilConjectures.CurveTrace.traceQuotMk 1 := by
  rw [WeilConjectures.CurveTrace.Trace.fixedPointTrace, ← WeilConjectures.CurveTrace.Trace.finsum_const_eq_natCard_smul]
  refine finsum_congr fun x ↦ ?_
  exact WeilConjectures.CurveTrace.Trace.compactTrace_point_const n p x.1

section ClaudeConj

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeConj

end WeilConjectures.CurveTrace.Trace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudeSheafAssembly

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeSheafAssembly


theorem _root_.WeilConjectures.CurveTrace.Trace.traceIdentity_finite (hn : n.Coprime p) {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ))
    [IsFinite c] (j : W ⟶ Z) [IsOpenImmersion j] (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n))
    (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) : WeilConjectures.CurveTrace.Trace.TraceIdentity n p c j K := by
  intro r _
  haveI : IsProper c := inferInstance
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (f := c)
  haveI : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion (f := j)
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace j
  haveI : IsNoetherian W := ⟨⟩
  exact WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_sheaves n p c j r
    (fun F hc hf ↦ WeilConjectures.CurveTrace.Trace.traceIdentityAt_finite_sheaf n p hn c j F hc hf r) K hK

end WeilConjectures.CurveTrace.Trace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


section 

universe u v

variable {R : Type u} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end 

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.comm_symm {C : Type*} [Category C] {A B : C} {φ : A ⟶ A} {ψ : B ⟶ B} (e : A ≅ B)
    (he : φ ≫ e.hom = e.hom ≫ ψ) : ψ ≫ e.symm.hom = e.symm.hom ≫ φ := by
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end Exact


theorem _root_.WeilConjectures.TraceFormula.Glue.coefPush_constructible {X V : Scheme.{0}} (i : X ⟶ V) [IsClosedImmersion i]
    [IsLocallyNoetherian V] (M : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)
    (hM : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj M)) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor V n).obj ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n i).obj M)) :=
  (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n i).app _)).mpr
    (WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp
      WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp i hM)


theorem _root_.WeilConjectures.TraceFormula.Glue.isCtf_rightDerived_closedImmersion {X V : Scheme.{0}} (i : X ⟶ V) [IsClosedImmersion i]
    [IsLocallyNoetherian V] {M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)} (hM : WeilConjectures.CurveTrace.Trace.IsCtf n M) :
    WeilConjectures.CurveTrace.Trace.IsCtf n ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n i).rightDerivedFunctorPlus.obj M) := by
  have : IsIntegralHom i := inferInstance
  exact WeilConjectures.TraceFormula.Glue.isCtf_of_iso_mapDerived n (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n i)
    (WeilConjectures.TraceFormula.Glue.rightDerivedPlusIsoOfExactGen _ M) hM (WeilConjectures.TraceFormula.Glue.coefPush_constructible n i) (WeilConjectures.TraceFormula.Glue.coefPush_fibre n i)


theorem _root_.WeilConjectures.TraceFormula.Glue.isCtf_pushforward_closedImmersion_aux {X V : Scheme.{0}} (i : X ⟶ V) [IsClosedImmersion i]
    [IsLocallyNoetherian V] {K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)} (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) :
    WeilConjectures.CurveTrace.Trace.IsCtf n ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (𝟙 X) i).obj K) :=
  WeilConjectures.TraceFormula.Glue.isCtf_rightDerived_closedImmersion n i (WeilConjectures.TraceFormula.Glue.isCtf_nativeDerivedShriekPlus_id n hK)

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_stalks (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n))
    (h : ∀ (q : ℤ) (t : Y'), IsIso ((Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt Y' t)).sheafFiber (A := Ab.{1}).map
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).map ((DerivedCategory.Plus.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y' n) q).map
        ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M))))) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M) := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro q
  have := WeilConjectures.TraceFormula.Glue.isIso_of_geomPt_fibers _ (h q)
  exact isIso_of_fully_faithful (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n) _

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_single
    (h : ∀ G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n, IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app (WeilConjectures.CurveTrace.Trace.singlePlus n G)))
    (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M) :=
  WeilConjectures.TraceFormula.Glue.rhoIso_of_single (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π') (WeilConjectures.TraceFormula.Glue.baseChangeΛ n g π g' π' H) h M

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_finite [NeZero n] {k : Type} [Field k] [PerfectField k]
    [IsProper g] (hg : WeilConjectures.TraceFormula.Additivity.LocallyProjective k g) {κ' : Type} [Field κ'] [Finite κ']
    (eY : Y' ≅ Spec (.of κ')) (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M) :=
  WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_single n g π g' π' H (fun G ↦
    WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_stalks n g π g' π' H _ fun q t ↦
      WeilConjectures.TraceFormula.Glue.isIso_stalk_derivedBaseChangeLambda_single_finite n g π g' π' H hg eY G q t) M

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_projectiveSpace_toSpec_zero (K : Type) [Field K] :
    IsIso (projectiveSpace.toSpec K 0) := by
  have h : projectiveSpace.toSpec K 0 = ProjSpace.π K 0 := WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π K 0
  rw [h]; infer_instance


theorem _root_.WeilConjectures.TraceFormula.Glue.isProjectiveOver_id (K : Type) [Field K] :
    WeilConjectures.IsProjectiveOver K (𝟙 (Spec (.of K))) := by
  have := WeilConjectures.TraceFormula.Glue.isIso_projectiveSpace_toSpec_zero K
  exact ⟨0, inv (projectiveSpace.toSpec K 0), inferInstance, IsIso.inv_hom_id _⟩


theorem _root_.WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    WeilConjectures.TraceFormula.Additivity.LocallyProjective K i := by
  have h := WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra


theorem _root_.WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase {κ : Type} [Field κ] {P V : Scheme.{0}} (fbar : P ⟶ V)
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ']
    (y : Spec (.of κ') ⟶ V) : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ' (pullback.snd fbar y) := by
  exact WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_snd_point fbar hproj y

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.TraceFormula.Glue.derivedBaseChangeIso_finite [NeZero n] {X Y X' : Scheme.{0}} {κ' : Type} [Field κ']
    [Finite κ'] (g : X ⟶ Y) (π : Spec (.of κ') ⟶ Y) (g' : X' ⟶ Spec (.of κ')) (π' : X' ⟶ X)
    (H : IsPullback π' g' g π) {k : Type} [Field k] [PerfectField k]
    [IsProper g] (hg : WeilConjectures.TraceFormula.Additivity.LocallyProjective k g) (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    Nonempty ((WeilConjectures.CurveTrace.Trace.pullbackPlus n π).obj
        ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj M) ≅
      (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g').rightDerivedFunctorPlus.obj
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n π').obj M)) :=
  WeilConjectures.TraceFormula.Glue.derivedBaseChangeIso_of_isIso n g π g' π' H M
    (WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_finite n g π g' π' H hg (Iso.refl _) M)


theorem _root_.WeilConjectures.TraceFormula.Glue.RfShriekΛ_pullback_finitePoint_iso [NeZero n] {κ : Type} [Field κ] [PerfectField κ]
    {U P V : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (fbar : P ⟶ V) [IsProper fbar]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ'] [Finite κ']
    (y : Spec (.of κ') ⟶ V) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) :
    Nonempty ((WeilConjectures.CurveTrace.Trace.pullbackPlus n y).obj ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) ≅
      (WeilConjectures.TraceFormula.Glue.RfShriekΛ n (pullback.snd j (pullback.fst fbar y)) (pullback.snd fbar y)).obj
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y))).obj K)) := by
  obtain ⟨a⟩ := WeilConjectures.TraceFormula.Glue.derivedBaseChangeIso_finite n fbar y (pullback.snd fbar y) (pullback.fst fbar y)
    (IsPullback.of_hasPullback fbar y) hproj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus j n).obj K)
  let b := (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackPlusIso n j (pullback.fst fbar y)
    (pullback.fst j (pullback.fst fbar y)) (pullback.snd j (pullback.fst fbar y))
    (IsPullback.of_hasPullback _ _)).app K
  exact ⟨a ≪≫ (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n (pullback.snd fbar y)).rightDerivedFunctorPlus.mapIso b⟩

variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]


theorem _root_.WeilConjectures.TraceFormula.Glue.localTrace_eq_of_compact_fibre {Y V U P : Scheme.{0}} (cY : Y ⟶ Spec (.of κ))
    (jV : V ⟶ Y) [IsOpenImmersion jV] (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ V)
    [IsProper fbar] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r]
    (y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r)
    (H1 : ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) ≅
        WeilConjectures.CurveTrace.Trace.compactSections n (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (pullback.snd j (pullback.fst fbar y.1)) (pullback.snd fbar y.1)).obj
            ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K)),
      ∀ r', WeilConjectures.CurveTrace.Trace.compactFrobenius n p (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) r' ≫ e.hom =
        e.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (pullback.snd j (pullback.fst fbar y.1)) (pullback.snd fbar y.1)).obj
            ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K)) r') :
    WeilConjectures.CurveTrace.Trace.localTrace n p cY jV r ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) y =
      WeilConjectures.CurveTrace.Trace.compactTrace n p (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) 1 := by
  obtain ⟨e, he⟩ := H1
  obtain ⟨b⟩ := WeilConjectures.TraceFormula.Glue.RfShriekΛ_pullback_finitePoint_iso n j fbar hproj y.1 K
  unfold WeilConjectures.CurveTrace.Trace.localTrace
  rw [WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ b 1]
  exact (WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso e (he 1)).symm

section Comparable

end Comparable

section Assembly

end Assembly

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable {X U P V Y : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (cY : Y ⟶ Spec (.of κ)) (jV : V ⟶ Y) [IsOpenImmersion jV]
  (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ V)

section Fibre

variable {κ' : Type} [Field κ'] (y : Spec (.of κ') ⟶ V)

end Fibre


theorem _root_.WeilConjectures.TraceFormula.Glue.compactSections_RfShriek [IsProper c] [IsProper cY] [IsProper fbar]
    (hc : WeilConjectures.IsProjectiveOver κ c) (hcY : WeilConjectures.IsProjectiveOver κ cY)
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) :
    ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n c jX K ≅ WeilConjectures.CurveTrace.Trace.compactSections n cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K),
      ∀ r, WeilConjectures.CurveTrace.Trace.compactFrobenius n p c jX K r ≫ e.hom =
        e.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) r :=
  -- étapes 1–6 de `GlueFibrationRf` (SGA 4 XVII 3.2.6, 5.1.6, 5.1.8 (a) ; *Rapport* 1.3, 1.4)
  WeilConjectures.TraceFormula.Glue.compactComparable_RfShriek n p c jX cY jV j fbar hc hcY hproj hcomp K


theorem _root_.WeilConjectures.TraceFormula.Glue.localTrace_RfShriek [IsProper fbar] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r] (y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r) :
    WeilConjectures.CurveTrace.Trace.localTrace n p cY jV r ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) y =
      WeilConjectures.CurveTrace.Trace.compactTrace n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1)
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.TraceFormula.Glue.fibreProj j fbar y.1)).obj K) 1 := by
  -- changement de base en `y` (SGA 4 XVII 5.2.6, résidu `RfShriekΛ_pullback_point_iso`), puis 6.C
  -- pour `T″` sur la fibre `U_y ⊂ P_y → Spec 𝔽_{q^r}` (`compactSections_RfShriek`, `r = 1`)
  exact WeilConjectures.TraceFormula.Glue.localTrace_eq_of_compact_fibre n p cY jV j fbar hproj K r y
    (WeilConjectures.TraceFormula.Glue.compactSections_RfShriek n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1) (𝟙 _) (𝟙 _)
      (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1)
      (WeilConjectures.TraceFormula.Glue.isProjectiveOver_of_locallyProjective _ _ (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase fbar hproj y.1))
      (WeilConjectures.TraceFormula.Glue.isProjectiveOver_id _) (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase fbar hproj y.1)
      (by simp only [Category.comp_id]) _)


theorem _root_.WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres [IsProper c] [IsProper cY] [IsProper fbar]
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r] :
    WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c jX K r =
      ∑ᶠ y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r,
        WeilConjectures.CurveTrace.Trace.fixedPointTrace n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1)
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.TraceFormula.Glue.fibreProj j fbar y.1)).obj K) 1 := by
  -- partition des points selon leur image, termes locaux par `pullbackPlusCompIso` et
  -- changement de corps (`GlueFibrationAux`, *Rapport* 6.C, FK II 3.14 (3))
  exact WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres_aux n p c jX cY jV j fbar hcomp K r


theorem _root_.WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_fibres [IsProper c] [IsProper cY] [IsProper fbar]
    (hc : WeilConjectures.IsProjectiveOver κ c) (hcY : WeilConjectures.IsProjectiveOver κ cY)
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ)
    [NeZero r]
    (hfib : ∀ y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r,
      WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1)
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.TraceFormula.Glue.fibreProj j fbar y.1)).obj K) 1)
    (hbase : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) r) :
    WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c jX K r := by
  obtain ⟨e, he⟩ := WeilConjectures.TraceFormula.Glue.compactSections_RfShriek n p c jX cY jV j fbar hc hcY hproj hcomp K
  have hT : WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c jX K r =
      WeilConjectures.CurveTrace.Trace.fixedPointTrace n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) r := by
    rw [WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres n p c jX cY jV j fbar hcomp K r, WeilConjectures.CurveTrace.Trace.fixedPointTrace]
    refine finsum_congr fun y ↦ ?_
    rw [WeilConjectures.TraceFormula.Glue.localTrace_RfShriek n p c jX cY jV j fbar hproj hcomp K r y]
    exact ((hfib y).derivedTrace_eq).symm
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt at hbase ⊢
  rw [hT]
  exact hbase.of_iso e.symm (WeilConjectures.TraceFormula.Glue.comm_symm e (he r))


theorem _root_.WeilConjectures.TraceFormula.Glue.isCtf_pushforward_closedImmersion {X V : Scheme.{0}} (i : X ⟶ V) [IsClosedImmersion i]
    [IsLocallyNoetherian V] {K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)} (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) :
    WeilConjectures.CurveTrace.Trace.IsCtf n ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (𝟙 X) i).obj K) :=
  WeilConjectures.TraceFormula.Glue.isCtf_pushforward_closedImmersion_aux n i hK


theorem _root_.WeilConjectures.TraceFormula.Glue.isFinite_fibreBase {U V : Scheme.{0}} (π : U ⟶ V) [IsFinite π] {κ' : Type} [Field κ']
    (y : Spec (.of κ') ⟶ V) : IsFinite (WeilConjectures.TraceFormula.Glue.fibreBase π y) := by
  infer_instance


theorem _root_.WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_finite [IsProper c] [IsProper cY] (hn : n.Coprime p)
    (π : U ⟶ V) [IsFinite π] (hc : WeilConjectures.IsProjectiveOver κ c)
    (hcY : WeilConjectures.IsProjectiveOver κ cY) (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ π)
    (hcomp : π ≫ jV ≫ cY = jX ≫ c)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) (r : ℕ) [NeZero r]
    (hbase : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (𝟙 U) π).obj K) r) :
    WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c jX K r := by
  refine WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_fibres n p c jX cY jV (𝟙 U) π hc hcY hproj
    (by rw [Category.id_comp]; exact hcomp) K r (fun y ↦ ?_) hbase
  have := WeilConjectures.TraceFormula.Glue.isFinite_fibreBase π y.1
  exact WeilConjectures.CurveTrace.Trace.traceIdentity_finite n p hn (WeilConjectures.TraceFormula.Glue.fibreBase π y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen (𝟙 U) π y.1) _
    (hK.pullback n _) 1

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


variable (n : ℕ) [NeZero n] (κ : Type) [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.isProper_projectiveSpace (N : ℕ) : IsProper (projectiveSpace.toSpec κ N) :=
  WeilConjectures.isProper_of_isProjectiveOver _ ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩

variable {κ}


theorem _root_.WeilConjectures.TraceFormula.Glue.traceIdentityAt_projective (hn : n.Coprime p) {X : Scheme.{0}} (f : X ⟶ Spec (.of κ))
    (hproj : WeilConjectures.IsProjectiveOver κ f) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n))
    (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) (r : ℕ) [NeZero r] : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p f (𝟙 X) K r := by
  have hfproj := hproj
  obtain ⟨N, i, hi, hcomp⟩ := hproj
  have := WeilConjectures.TraceFormula.Glue.isProper_projectiveSpace κ N
  have hf : IsProper f := by rw [← hcomp]; infer_instance
  have hiproj := WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion κ (projectiveSpace.toSpec κ N) i
  refine WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_finite n p f (𝟙 X) (projectiveSpace.toSpec κ N) (𝟙 _) hn i hfproj
    ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩ hiproj
    (by rw [Category.id_comp, Category.id_comp, hcomp]) K hK r ?_
  exact WeilConjectures.TraceFormula.Glue.traceIdentityAt_projectiveSpace n p hn N _ (WeilConjectures.TraceFormula.Glue.isCtf_pushforward_closedImmersion n i hK) r

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditivePoint
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace

open WeilConjectures.TraceFormula


attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Models

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}} {g : X ⟶ X} {N : ℕ}

end Models

section Main

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]


theorem _root_.WeilConjectures.TraceFormula.Glue.natCard_ratPt_eq_pointCount (m : ℕ) [NeZero m] :
    Nat.card (WeilConjectures.CurveTrace.Trace.RatPt (κ := k) p f (𝟙 X) m) = pointCount p f m := by
  rw [pointCount, dif_neg (NeZero.ne m), pointsOver]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [Category.id_comp])


theorem _root_.WeilConjectures.TraceFormula.Glue.isNoetherian_of_isProjectiveOver (hproj : WeilConjectures.IsProjectiveOver k f) :
    IsNoetherian X := by
  have := WeilConjectures.isProper_of_isProjectiveOver f hproj
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟩

theorem _root_.solution (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p)
    {d : ℕ} (M : WeilConjectures.TraceFormula.PerfectModel ℓ (WeilConjectures.Etale.geom f) (WeilConjectures.Etale.geomFrob p f) (2 * d))
    (hM : ∀ ν m, 1 ≤ m →
      WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections (ℓ ^ (ν + 1)) f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius (ℓ ^ (ν + 1)) p f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X) m)
        (WeilConjectures.CurveTrace.traceQuotAddEquiv.symm
          (∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m)))) :
    WeilConjectures.TraceFormula.GlueTraceHyp p f ℓ M := by
  intro m hm ν
  have : NeZero m := ⟨by omega⟩
  have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : (ℓ ^ (ν + 1)).Coprime p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Fact.out Fact.out).mpr hℓ)
  have := WeilConjectures.TraceFormula.Glue.isNoetherian_of_isProjectiveOver f hproj
  have h₁ := WeilConjectures.TraceFormula.Glue.traceIdentityAt_projective (ℓ ^ (ν + 1)) p hn f hproj _
    (WeilConjectures.CurveTrace.Trace.isCtf_constPlus (ℓ ^ (ν + 1)) X) m
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt at h₁
  rw [WeilConjectures.CurveTrace.Trace.fixedPointTrace_const, WeilConjectures.TraceFormula.Glue.natCard_ratPt_eq_pointCount] at h₁
  have h := congrArg WeilConjectures.CurveTrace.traceQuotAddEquiv (h₁.unique (hM ν m hm))
  rw [AddEquiv.apply_symm_apply, map_nsmul, WeilConjectures.CurveTrace.traceQuotAddEquiv_mk, nsmul_eq_mul, mul_one] at h
  exact h

end Main

end WeilConjectures.TraceFormula.Glue

end

end
