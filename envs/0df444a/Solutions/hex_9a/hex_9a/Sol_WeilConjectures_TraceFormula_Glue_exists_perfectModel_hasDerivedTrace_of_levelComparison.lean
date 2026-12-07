-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.exists_perfectModel_hasDerivedTrace_of_levelComparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:11:38.79925+00:00
-- url     : https://prove2.me/submissions/f353e724-2755-4956-bc1b-0f998e7c3973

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
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_5d.hex_a0.Def_WeilConjectures_TraceFormula_CorollaryLamAlg
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_ba.hex_31.Def_WeilConjectures_TraceFormula_CorollaryNoetherProjMain
import Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain
import Definitions.hex_a7.hex_11.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy3
import Definitions.hex_5e.hex_ac.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy2
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_8b.hex_b8.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedComplement
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_5d.hex_69.Def_WeilConjectures_TraceFormula_GlueAlg
import Definitions.hex_6b.hex_ab.Def_WeilConjectures_TraceFormula_GlueLevel
import Definitions.hex_b6.hex_20.Def_WeilConjectures_TraceFormula_GlueModel
import Definitions.hex_74.hex_8f.Def_WeilConjectures_TraceFormula_HomotopyLevelSystem
import Definitions.hex_8f.hex_14.Def_WeilConjectures_TraceFormula_HomotopyLevelSystemComplement
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_0d.hex_59.Def_WeilConjectures_TraceFormula_MinimalModelRectificationComplement
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu
import Definitions.hex_80.hex_b5.Def_WeilConjectures_TraceFormula_ProjMuSourceFibre
import Definitions.hex_d7.hex_40.Def_WeilConjectures_TraceFormula_ProjP1N
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel
import Definitions.hex_07.hex_d2.Def_WeilConjectures_TraceFormula_QuasiIsoModelComplement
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
import Theorems.hex_54.hex_90.Thm_WeilConjectures_TraceFormula_Assembly_finite_Hfin
import Theorems.hex_6e.hex_6e.Thm_WeilConjectures_TraceFormula_Finiteness_genericSepFactorHyp
import Theorems.hex_73.hex_47.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_finite
import Theorems.hex_75.hex_30.Thm_WeilConjectures_TraceFormula_Finiteness_radicialPushforwardHyp
import Theorems.hex_5e.hex_cf.Thm_WeilConjectures_TraceFormula_Glue_hasDerivedTrace_of_lift
import Theorems.hex_01.hex_f0.Thm_WeilConjectures_TraceFormula_Minimal_minimalModelHyp
import Theorems.hex_dc.hex_f7.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_pnGeomHyp
import Theorems.hex_7f.hex_cd.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_pnHcCompareHyp_of_geom
import Theorems.hex_48.hex_19.Thm_WeilConjectures_TraceFormula_ModEll_pnFin_succ
import Theorems.hex_5a.hex_95.Thm_WeilConjectures_TraceFormula_ModEll_pnFin_zero
import Theorems.hex_c2.hex_13.Thm_WeilConjectures_TraceFormula_Model_Cx_exists_lift
import Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
import Theorems.hex_51.hex_ce.Thm_WeilConjectures_TraceFormula_NoetherProj_exists_finite_PS
import Theorems.hex_a8.hex_ad.Thm_WeilConjectures_TraceFormula_Rq_isZero_higherDirectImage_P1W
import Theorems.hex_9a.hex_57.Thm_WeilConjectures_TraceFormula_Univ_exists_freeModelU
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Assembly

variable {ℓ : ℕ} [Fact ℓ.Prime]


theorem _root_.WeilConjectures.TraceFormula.Minimal.htpySystem_of_quasiIsoSystem' {N : ℕ} (Q : WeilConjectures.TraceFormula.Minimal.QuasiIsoSystem ℓ N) : Nonempty (WeilConjectures.TraceFormula.Minimal.Rectified Q) :=
  WeilConjectures.TraceFormula.Minimal.htpySystem_of_quasiIsoSystem WeilConjectures.TraceFormula.Minimal.minimalModelHyp Q

section Weil

end Weil

end WeilConjectures.TraceFormula.Minimal

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Lemmas

variable {ℓ}

end Lemmas

section Induction

variable {ℓ} (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0}) (hc : WeilConjectures.TraceFormula.ModEll.RqConstrHyp ℓ) (hv : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)

end Induction


theorem _root_.WeilConjectures.TraceFormula.ModEll.pnFin (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0}) (hc : WeilConjectures.TraceFormula.ModEll.RqConstrHyp ℓ) (hv : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ) :
    WeilConjectures.TraceFormula.ModEll.PNFin ℓ := by
  intro Ω _ _ hℓ N
  induction N with
  | zero => exact fun G hG _ i ↦ WeilConjectures.TraceFormula.ModEll.pnFin_zero hrad G hG i
  | succ N ih => exact fun G hG hℓG i ↦ WeilConjectures.TraceFormula.ModEll.pnFin_succ hrad hc hv hℓ N ih i G hG hℓG

end WeilConjectures.TraceFormula.ModEll

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Assembly

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Const

variable [Fact ℓ.Prime] {Y : Scheme.{0}}

lemma _root_.WeilConjectures.TraceFormula.ModEll.isConstructibleTorsion_const : FiniteFields.Etale.IsConstructibleTorsion (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam.{0} ℓ 0)) :=
  WeilConjectures.Etale.isConstructibleTorsion_constant Y (WeilConjectures.Etale.Lam.{0} ℓ 0)

lemma _root_.WeilConjectures.TraceFormula.ModEll.nsmul_id_Lam : ℓ • 𝟙 (WeilConjectures.Etale.Lam.{0} ℓ 0) = 0 := by
  ext ⟨x⟩
  apply ULift.ext
  change ℓ • x = 0
  have : (ℓ : ZMod (ℓ ^ (0 + 1))) = 0 := by
    rw [pow_one]; exact ZMod.natCast_self ℓ
  rw [nsmul_eq_mul, this, zero_mul]

lemma _root_.WeilConjectures.TraceFormula.ModEll.nsmul_id_const : ℓ • 𝟙 (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam.{0} ℓ 0)) = 0 := by
  change ℓ • 𝟙 ((constantSheaf (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1}).obj (WeilConjectures.Etale.Lam.{0} ℓ 0)) = 0
  rw [← (constantSheaf (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1}).map_id, ← Functor.map_nsmul,
    WeilConjectures.TraceFormula.ModEll.nsmul_id_Lam, Functor.map_zero]

end Const

section Geom

variable {ℓ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)
  {N : ℕ} {Y : Scheme.{0}} (j : Y ⟶ WeilConjectures.TraceFormula.Proj.PS Ω N) [IsClosedImmersion j]

include hℓ j in

theorem _root_.WeilConjectures.TraceFormula.ModEll.finite_Hfin_of_closed (h : WeilConjectures.TraceFormula.ModEll.PNFin ℓ) (i : ℕ) : Finite (WeilConjectures.Etale.Hfin ℓ Y 0 i) := by
  let G := (FiniteFields.Etale.smallEtalePushforward j).obj (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam.{0} ℓ 0))
  have hG : FiniteFields.Etale.IsConstructibleTorsion G :=
    WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion j (WeilConjectures.TraceFormula.ModEll.isConstructibleTorsion_const ℓ)
  have hℓG : ℓ • 𝟙 G = 0 := WeilConjectures.TraceFormula.ModEll.nsmul_id_map (FiniteFields.Etale.smallEtalePushforward j) (WeilConjectures.TraceFormula.ModEll.nsmul_id_const ℓ)
  have := h Ω hℓ N G hG hℓG i
  exact Finite.of_equiv _ (WeilConjectures.Etale.HClosedEquiv j (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam.{0} ℓ 0)) i).toEquiv

include hℓ j in

theorem _root_.WeilConjectures.TraceFormula.ModEll.subsingleton_Hfin_of_noether (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0})
    (hnoe : WeilConjectures.TraceFormula.ModEll.NoetherProjHyp) (hcd : WeilConjectures.TraceFormula.ModEll.PNCdHyp ℓ) (n : ℕ)
    (hs : SmoothOfRelativeDimension n (j ≫ ProjSpace.π Ω N)) (i : ℕ) (hi : 2 * n < i) :
    Subsingleton (WeilConjectures.Etale.Hfin ℓ Y 0 i) := by
  obtain ⟨π, hπ, -⟩ := hnoe Ω N n Y j inferInstance hs
  let G := (FiniteFields.Etale.smallEtalePushforward π).obj (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam.{0} ℓ 0))
  have hG : FiniteFields.Etale.IsConstructibleTorsion G :=
    WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite hrad WeilConjectures.TraceFormula.Finiteness.genericSepFactorHyp π
      (WeilConjectures.TraceFormula.ModEll.isConstructibleTorsion_const ℓ)
  have hℓG : ℓ • 𝟙 G = 0 := WeilConjectures.TraceFormula.ModEll.nsmul_id_map (FiniteFields.Etale.smallEtalePushforward π) (WeilConjectures.TraceFormula.ModEll.nsmul_id_const ℓ)
  have := hcd Ω hℓ n G hG hℓG i hi
  exact (WeilConjectures.Etale.HFiniteEquiv π (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam.{0} ℓ 0)) i).toEquiv.symm.subsingleton

end Geom

section BaseChange

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))


lemma _root_.WeilConjectures.TraceFormula.ModEll.isPullback_congr' {C : Type*} [Category* C] {P X Y Z : C} {fst : P ⟶ X} {snd snd' : P ⟶ Y}
    {f f' : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (h₁ : snd = snd') (h₂ : f = f') :
    IsPullback fst snd' f' g := by
  subst h₁ h₂
  exact h


lemma _root_.WeilConjectures.TraceFormula.ModEll.projectiveSpace_toSpec_eq_π (N : ℕ) :
    WeilConjectures.projectiveSpace.toSpec k N = ProjSpace.π k N := by
  unfold WeilConjectures.projectiveSpace.toSpec ProjSpace.π
  congr 3

variable {N : ℕ} (i : X ⟶ WeilConjectures.TraceFormula.Proj.PS k N) (hi : i ≫ ProjSpace.π k N = f)

include hi in
lemma _root_.WeilConjectures.TraceFormula.ModEll.isPullback_geomEmb :
    IsPullback (pullback.fst f (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.ModEll.geomEmb f i hi) i
      (ProjSpace.map k (AlgebraicClosure k) N) :=
  IsPullback.of_bot' (WeilConjectures.TraceFormula.ModEll.isPullback_congr' (IsPullback.of_hasPullback f (WeilConjectures.Etale.toBase k)) rfl hi.symm)
    (ProjSpace.isPullback_map k (AlgebraicClosure k) N)

include hi in
lemma _root_.WeilConjectures.TraceFormula.ModEll.geomEmb_π : WeilConjectures.TraceFormula.ModEll.geomEmb f i hi ≫ ProjSpace.π (AlgebraicClosure k) N = WeilConjectures.Etale.geomToSpec f :=
  IsPullback.lift_snd _ _ _ _

include hi in
lemma _root_.WeilConjectures.TraceFormula.ModEll.isClosedImmersion_geomEmb [IsClosedImmersion i] : IsClosedImmersion (WeilConjectures.TraceFormula.ModEll.geomEmb f i hi) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (WeilConjectures.TraceFormula.ModEll.isPullback_geomEmb f i hi)
    inferInstance

include hi in
lemma _root_.WeilConjectures.TraceFormula.ModEll.smooth_geomEmb (n : ℕ) [SmoothOfRelativeDimension n f] :
    SmoothOfRelativeDimension n (WeilConjectures.TraceFormula.ModEll.geomEmb f i hi ≫ ProjSpace.π (AlgebraicClosure k) N) := by
  rw [WeilConjectures.TraceFormula.ModEll.geomEmb_π]
  have := smoothOfRelativeDimension_isStableUnderBaseChange n
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
    (IsPullback.of_hasPullback f (WeilConjectures.Etale.toBase k)) inferInstance

end BaseChange

section Assembly

variable (p : ℕ) [Fact p.Prime] [Fact ℓ.Prime]

lemma _root_.WeilConjectures.TraceFormula.ModEll.natCast_ne_zero_algebraicClosure {k : Type} [Field k] [CharP k p] (hℓ : ℓ ≠ p) :
    (ℓ : AlgebraicClosure k) ≠ 0 := by
  have hk : (ℓ : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p ℓ]
    intro hd
    rcases (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 hd with h
    exact hℓ h.symm
  rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
  exact (map_ne_zero _).2 hk


theorem _root_.WeilConjectures.TraceFormula.ModEll.modEll_finite_of (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0}) (hc : WeilConjectures.TraceFormula.ModEll.RqConstrHyp ℓ)
    (hv : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ) (k : Type) [Field k] [CharP k p] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) (i : ℕ) :
    Finite (WeilConjectures.Etale.Hfin ℓ (WeilConjectures.Etale.geom f) 0 i) := by
  obtain ⟨N, j, hj, hjf⟩ := hproj
  rw [WeilConjectures.TraceFormula.ModEll.projectiveSpace_toSpec_eq_π] at hjf
  have : IsClosedImmersion (WeilConjectures.TraceFormula.ModEll.geomEmb f j hjf) := WeilConjectures.TraceFormula.ModEll.isClosedImmersion_geomEmb f j hjf
  exact WeilConjectures.TraceFormula.ModEll.finite_Hfin_of_closed (WeilConjectures.TraceFormula.ModEll.natCast_ne_zero_algebraicClosure ℓ p hℓ) (WeilConjectures.TraceFormula.ModEll.geomEmb f j hjf)
    (WeilConjectures.TraceFormula.ModEll.pnFin ℓ hrad hc hv) i


theorem _root_.WeilConjectures.TraceFormula.ModEll.modEll_vanish_of (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0}) (hnoe : WeilConjectures.TraceFormula.ModEll.NoetherProjHyp)
    (hcd : WeilConjectures.TraceFormula.ModEll.PNCdHyp ℓ) (k : Type) [Field k] [CharP k p] (n : ℕ) {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension n f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) (i : ℕ) (hi : 2 * n < i) :
    Subsingleton (WeilConjectures.Etale.Hfin ℓ (WeilConjectures.Etale.geom f) 0 i) := by
  obtain ⟨N, j, hj, hjf⟩ := hproj
  rw [WeilConjectures.TraceFormula.ModEll.projectiveSpace_toSpec_eq_π] at hjf
  have : IsClosedImmersion (WeilConjectures.TraceFormula.ModEll.geomEmb f j hjf) := WeilConjectures.TraceFormula.ModEll.isClosedImmersion_geomEmb f j hjf
  exact WeilConjectures.TraceFormula.ModEll.subsingleton_Hfin_of_noether (WeilConjectures.TraceFormula.ModEll.natCast_ne_zero_algebraicClosure ℓ p hℓ) (WeilConjectures.TraceFormula.ModEll.geomEmb f j hjf)
    hrad hnoe hcd n (WeilConjectures.TraceFormula.ModEll.smooth_geomEmb f j hjf n) i hi


theorem _root_.WeilConjectures.TraceFormula.ModEll.modEllHyp_of (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0}) (hc : WeilConjectures.TraceFormula.ModEll.RqConstrHyp ℓ)
    (hv : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ) (hnoe : WeilConjectures.TraceFormula.ModEll.NoetherProjHyp) (hcd : WeilConjectures.TraceFormula.ModEll.PNCdHyp ℓ) : WeilConjectures.TraceFormula.Assembly.ModEllHyp p ℓ := by
  intro k _ _ _ n X f hs _ hproj hℓ
  exact ⟨fun i ↦ WeilConjectures.TraceFormula.ModEll.modEll_finite_of ℓ p hrad hc hv k f hproj hℓ i,
    fun i hi ↦ WeilConjectures.TraceFormula.ModEll.modEll_vanish_of ℓ p hrad hnoe hcd k n f hproj hℓ i hi⟩

end Assembly

section Weil

end Weil

end WeilConjectures.TraceFormula.ModEll

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.NoetherProj

open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Assembly

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra


theorem _root_.WeilConjectures.TraceFormula.NoetherProj.noetherProjHyp : WeilConjectures.TraceFormula.ModEll.NoetherProjHyp := by
  intro Ω _ _ N n Y j hj hs
  have : IsFinite j := inferInstance
  exact WeilConjectures.TraceFormula.NoetherProj.exists_finite_PS j (WeilConjectures.TraceFormula.NoetherProj.topologicalKrullDim_le_of_smooth (j ≫ ProjSpace.π Ω N) n)

end WeilConjectures.TraceFormula.NoetherProj

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Induction

variable {ℓ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)


theorem _root_.WeilConjectures.TraceFormula.ModEll.PNCd.pnCd_zero (G : FiniteFields.Etale.SmallEtaleAbelianSheaf (WeilConjectures.TraceFormula.Proj.PS Ω 0)) (i : ℕ) (hi : 2 * 0 < i) :
    Subsingleton (G.H i) := by
  let π := ProjSpace.π Ω 0
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have : Subsingleton (((FiniteFields.Etale.smallEtalePushforward π).obj G).H (i + 1)) :=
    inferInstanceAs (Subsingleton (FiniteFields.Etale.SmallEtaleCohomology (WeilConjectures.Etale.SK Ω) _ (i + 1)))
  exact (WeilConjectures.Etale.HFiniteEquiv π G (i + 1)).toEquiv.symm.subsingleton

end Induction


theorem _root_.WeilConjectures.TraceFormula.ModEll.PNCd.pnCdHyp_of (hc : WeilConjectures.TraceFormula.ModEll.RqConstrHyp ℓ) (hv : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ) (hcmp : WeilConjectures.TraceFormula.ModEll.PNCd.PNHcCompareHyp ℓ) :
    WeilConjectures.TraceFormula.ModEll.PNCdHyp ℓ := by
  intro Ω _ _ hℓ n
  induction n with
  | zero => exact fun G _ _ i hi ↦ WeilConjectures.TraceFormula.ModEll.PNCd.pnCd_zero G i hi
  | succ n ih => exact fun G hG hℓG i hi ↦ WeilConjectures.TraceFormula.ModEll.PNCd.pnCd_succ hℓ hc hv hcmp n ih G hG hℓG i hi


theorem _root_.WeilConjectures.TraceFormula.ModEll.PNCd.modEllHyp_of_pnHcCompare (p : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hrad : WeilConjectures.TraceFormula.Finiteness.RadicialPushforwardHyp.{0}) (hc : WeilConjectures.TraceFormula.ModEll.RqConstrHyp ℓ) (hv : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ)
    (hnoe : WeilConjectures.TraceFormula.ModEll.NoetherProjHyp) (hcmp : WeilConjectures.TraceFormula.ModEll.PNCd.PNHcCompareHyp ℓ) :
    WeilConjectures.TraceFormula.Assembly.ModEllHyp p ℓ :=
  WeilConjectures.TraceFormula.ModEll.modEllHyp_of ℓ p hrad hc hv hnoe (WeilConjectures.TraceFormula.ModEll.PNCd.pnCdHyp_of ℓ hc hv hcmp)

end WeilConjectures.TraceFormula.ModEll.PNCd

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

variable (ℓ : ℕ)


theorem _root_.WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp : WeilConjectures.TraceFormula.ModEll.PNCd.PNHcCompareHyp ℓ := WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp_of_geom ℓ WeilConjectures.TraceFormula.ModEll.PNHc.pnGeomHyp

end WeilConjectures.TraceFormula.ModEll.PNHc

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj

open WeilConjectures.TraceFormula.Finiteness WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false

section General

variable (K : Type) [Field K] [PerfectField K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
  [LocallyOfFiniteType t] {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ WeilConjectures.TraceFormula.Proj.P1W T)
  (he : e.hom ≫ WeilConjectures.TraceFormula.Proj.P1W.π T = f) {F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} (hF : FiniteFields.Etale.IsConstructibleTorsion F)
  (n : ℕ) (hn : (n : K) ≠ 0) (hnF : n • 𝟙 F = 0)

end General

open ModEll


theorem _root_.WeilConjectures.TraceFormula.Rq.rqVanishHyp (ℓ : ℕ) : WeilConjectures.TraceFormula.ModEll.RqVanishHyp ℓ := by
  intro Ω _ _ hℓ N F hF hℓF b hb
  exact WeilConjectures.TraceFormula.Rq.isZero_higherDirectImage_P1W Ω (ProjSpace.π Ω N) (WeilConjectures.TraceFormula.Proj.eSP Ω N) (WeilConjectures.TraceFormula.Proj.eSP_hom_π Ω N) hF ℓ hℓ hℓF b hb

end WeilConjectures.TraceFormula.Rq

end

end

section

namespace WeilConjectures.TraceFormula.ModEll

theorem _root_.WeilConjectures.TraceFormula.ModEll.modEllHyp_of_pnHcCompare' (ℓ p : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hcmp : WeilConjectures.TraceFormula.ModEll.PNCd.PNHcCompareHyp ℓ) : WeilConjectures.TraceFormula.Assembly.ModEllHyp p ℓ :=
  WeilConjectures.TraceFormula.ModEll.PNCd.modEllHyp_of_pnHcCompare ℓ p WeilConjectures.TraceFormula.Finiteness.radicialPushforwardHyp (WeilConjectures.TraceFormula.Rq.rqConstrHyp ℓ)
    (WeilConjectures.TraceFormula.Rq.rqVanishHyp ℓ) WeilConjectures.TraceFormula.NoetherProj.noetherProjHyp hcmp


theorem _root_.WeilConjectures.TraceFormula.ModEll.modEllHyp (ℓ p : ℕ) [Fact p.Prime] [Fact ℓ.Prime] : WeilConjectures.TraceFormula.Assembly.ModEllHyp p ℓ :=
  WeilConjectures.TraceFormula.ModEll.modEllHyp_of_pnHcCompare' ℓ p (WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp ℓ)

end WeilConjectures.TraceFormula.ModEll

end

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

attribute [instance] WeilConjectures.TraceFormula.Model.Cx.acg WeilConjectures.TraceFormula.Model.Cx.mod

namespace Cx

section Basic

variable {R : Type u} [CommRing R] (C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R)

end Basic

section Chain

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u', v'} S} {E : WeilConjectures.TraceFormula.Model.Cx.{u'', v''} T}

variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

end Chain

section QIso

variable {R : Type u} [CommRing R] {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u, v'} R} {E : WeilConjectures.TraceFormula.Model.Cx.{u, v''} R}

variable {f : ∀ i, C.X i →ₗ[R] D.X i}

lemma _root_.WeilConjectures.TraceFormula.Model.Cx.IsQIso.comp {k : ∀ i, D.X i →ₗ[R] E.X i} (hf : WeilConjectures.TraceFormula.Model.Cx.IsChain C D f) (hk : WeilConjectures.TraceFormula.Model.Cx.IsChain D E k)
    (hq : WeilConjectures.TraceFormula.Model.Cx.IsQIso C D f) (hq' : WeilConjectures.TraceFormula.Model.Cx.IsQIso D E k) : WeilConjectures.TraceFormula.Model.Cx.IsQIso C E fun i ↦ (k i).comp (f i) :=
  isQIso_of_bijective (hf.comp hk) fun i ↦ by
    have : (WeilConjectures.TraceFormula.Model.Cx.Hmap (hf.comp hk) i : C.H i → E.H i) = WeilConjectures.TraceFormula.Model.Cx.Hmap hk i ∘ WeilConjectures.TraceFormula.Model.Cx.Hmap hf i :=
      funext (WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply hf hk i)
    rw [this]
    exact (hq'.bijective_Hmap hk i).comp (hq.bijective_Hmap hf i)

end QIso

end Cx

end WeilConjectures.TraceFormula.Model

end

end

section

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : WeilConjectures.TraceFormula.MatCx R r} {D : WeilConjectures.TraceFormula.MatCx R r'} {E : WeilConjectures.TraceFormula.MatCx R r''}

lemma _root_.WeilConjectures.TraceFormula.Model.lin_mat (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) (i : ℕ) (x : C.toCx.X i) :
    WeilConjectures.TraceFormula.Model.lin (C := C) (D := D) (WeilConjectures.TraceFormula.Model.mat g) i x = g i x :=
  LinearMap.toMatrix'_mulVec (g i) x

lemma _root_.WeilConjectures.TraceFormula.Model.mat_ext {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v ↦ by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

lemma _root_.WeilConjectures.TraceFormula.Model.mat_mulVec (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) (i : ℕ) (v : Fin (r i) → R) :
    WeilConjectures.TraceFormula.Model.mat g i *ᵥ v = g i v :=
  LinearMap.toMatrix'_mulVec (g i) v

lemma _root_.WeilConjectures.TraceFormula.Model.isHom_mat {g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i} (hg : WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx D.toCx g) :
    WeilConjectures.TraceFormula.Minimal.IsHom C D (WeilConjectures.TraceFormula.Model.mat g) := fun i ↦ WeilConjectures.TraceFormula.Model.mat_ext fun v ↦ by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, WeilConjectures.TraceFormula.Model.mat_mulVec, WeilConjectures.TraceFormula.Model.mat_mulVec]
  exact hg i v

lemma _root_.WeilConjectures.TraceFormula.Model.toCx_bound {N : ℕ} (hr : ∀ i, N < i → r i = 0) :
    ∀ i, N < i → Subsingleton (C.toCx.X i) := fun i hi ↦ by
  change Subsingleton (Fin (r i) → R)
  rw [hr i hi]
  infer_instance

instance _root_.WeilConjectures.TraceFormula.Model.toCx_moduleProjective (i : ℕ) : Module.Projective R (C.toCx.X i) :=
  inferInstanceAs (Module.Projective R (Fin (r i) → R))

end Mat

section Nakayama

end Nakayama

end WeilConjectures.TraceFormula.Model

end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly WeilConjectures.TraceFormula.Lam

universe u w

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma _root_.WeilConjectures.TraceFormula.Univ.nonempty_levelModelU {ν : ℕ} (L : WeilConjectures.TraceFormula.Model.Cx.{0, w} (ZMod (ℓ ^ (ν + 1))))
    [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1))) (L.X i)] {M : ℕ}
    (hL : ∀ i, M < i → Subsingleton (L.X i)) (hfin : ∀ i, Finite (L.H i)) {N : ℕ}
    (hvan : ∀ i, N < i → Subsingleton (L.H i)) : Nonempty (WeilConjectures.TraceFormula.Univ.LevelModelU L N) := by
  obtain ⟨r, C, u, hr, hu, hq⟩ := WeilConjectures.TraceFormula.Univ.exists_freeModelU L hL hfin hvan
  exact ⟨⟨r, C, u, hr, hu, hq⟩⟩

variable {ν : ℕ} {L : WeilConjectures.TraceFormula.Model.Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

omit [Fact ℓ.Prime] in

lemma _root_.WeilConjectures.TraceFormula.Univ.LevelModelU.exists_endo (P : WeilConjectures.TraceFormula.Univ.LevelModelU L N)
    {F : ∀ i, L.X i →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i} (hF : WeilConjectures.TraceFormula.Model.Cx.IsChain L L F) :
    ∃ φ : ∀ i, Matrix (Fin (P.r i)) (Fin (P.r i)) (ZMod (ℓ ^ (ν + 1))), P.C.IsEndo φ ∧
      WeilConjectures.TraceFormula.Model.Cx.Htp P.C.toCx L (fun i ↦ (P.u i).comp (WeilConjectures.TraceFormula.Model.lin (C := P.C) (D := P.C) φ i))
        fun i ↦ (F i).comp (P.u i) := by
  obtain ⟨w, hw, hww⟩ := WeilConjectures.TraceFormula.Model.Cx.exists_lift (WeilConjectures.TraceFormula.Model.toCx_bound P.r_eq_zero) P.hu P.hq (P.hu.comp hF)
  refine ⟨WeilConjectures.TraceFormula.Model.mat w, WeilConjectures.TraceFormula.Model.isHom_mat hw, hww.congr (fun i x ↦ ?_) fun _ _ ↦ rfl⟩
  change P.u i (w i x) = P.u i (WeilConjectures.TraceFormula.Model.lin (C := P.C) (D := P.C) (WeilConjectures.TraceFormula.Model.mat w) i x)
  rw [WeilConjectures.TraceFormula.Model.lin_mat]

section Assembly

end Assembly

section Final

end Final

end WeilConjectures.TraceFormula.Univ

end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly WeilConjectures.TraceFormula.Lam WeilConjectures.TraceFormula.Univ

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Assembly

variable {X : Scheme.{0}} {g : X ⟶ X}


theorem _root_.WeilConjectures.TraceFormula.Glue.nonempty_levelLift (Lm : WeilConjectures.TraceFormula.Lam.LamModelU.{0, 1} ℓ X g) (N : ℕ)
    (hfin : ∀ i, Finite (WeilConjectures.Etale.Hfin ℓ X 0 i)) (hvan : ∀ i, N < i → Subsingleton (WeilConjectures.Etale.Hfin ℓ X 0 i))
    (ν : ℕ) : Nonempty (WeilConjectures.TraceFormula.Glue.LevelLift (Lm.L ν) (Lm.F ν) N) := by
  have := Lm.flat
  obtain ⟨M, hM⟩ := Lm.bound ν
  obtain ⟨P⟩ := WeilConjectures.TraceFormula.Univ.nonempty_levelModelU (Lm.L ν) hM (fun i ↦ by
      have := WeilConjectures.TraceFormula.Assembly.finite_Hfin ℓ X i (hfin i) ν
      exact Finite.of_equiv _ (Lm.e ν i).toEquiv) fun i hi ↦ by
      have := WeilConjectures.TraceFormula.Assembly.subsingleton_Hfin ℓ X i (hvan i hi) ν
      exact (Lm.e ν i).symm.toEquiv.subsingleton
  obtain ⟨φ, hφe, hφu⟩ := P.exists_endo (Lm.F_chain ν)
  exact ⟨⟨P, φ, hφe, hφu⟩⟩


theorem _root_.WeilConjectures.TraceFormula.Glue.exists_perfectModel_of_lifts (Lm : WeilConjectures.TraceFormula.Lam.LamModelU.{0, 1} ℓ X g) (N : ℕ)
    (Lf : ∀ ν, WeilConjectures.TraceFormula.Glue.LevelLift (Lm.L ν) (Lm.F ν) N) :
    ∃ M : WeilConjectures.TraceFormula.PerfectModel ℓ X g N, ∀ ν m,
      ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m) =
        ∑ i ∈ Finset.range (N + 1), (-1) ^ i * Matrix.trace ((Lf ν).φ i ^ m) := by
  let Q := WeilConjectures.TraceFormula.Glue.quasiIsoModelOfLifts Lm N Lf
  obtain ⟨Rc⟩ := WeilConjectures.TraceFormula.Minimal.htpySystem_of_quasiIsoSystem' Q.Q
  refine ⟨(Q.toHtpyModel Rc).toPerfectModel, fun ν m ↦ ?_⟩
  refine ((Q.toHtpyModel Rc).S.altTrace_strictify N (Q.toHtpyModel Rc).r_eq_zero ν m).trans ?_
  exact Rc.altTrace_eq ν m

end Assembly

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Lam WeilConjectures.TraceFormula.Univ

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section GK

variable (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{0}) (ν : ℕ)

end GK

section Level

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

theorem _root_.solution (d : ℕ)
    [SmoothOfRelativeDimension d f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p)
    (hB : ∀ ν, ∃ e : DerivedCategory.Q.obj (WeilConjectures.TraceFormula.Glue.liftAb (WeilConjectures.TraceFormula.Lam.GK ℓ (WeilConjectures.Etale.geom f) ν) (WeilConjectures.TraceFormula.Glue.GK_killedZ ℓ (WeilConjectures.Etale.geom f) ν)) ≅
        WeilConjectures.CurveTrace.Trace.compactSections (ℓ ^ (ν + 1)) f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X),
      DerivedCategory.Q.map (WeilConjectures.TraceFormula.Glue.liftAbMap (WeilConjectures.TraceFormula.Lam.frobMap ℓ (WeilConjectures.TraceFormula.Noether.frobAut p f).hom ν)) ≫ e.hom =
        e.hom ≫ DerivedCategory.Plus.ι.map
          (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius (ℓ ^ (ν + 1)) p f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X))) :
    ∃ M : WeilConjectures.TraceFormula.PerfectModel ℓ (WeilConjectures.Etale.geom f) (WeilConjectures.Etale.geomFrob p f) (2 * d), ∀ ν m, 1 ≤ m →
      WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections (ℓ ^ (ν + 1)) f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius (ℓ ^ (ν + 1)) p f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X) m)
        (WeilConjectures.CurveTrace.traceQuotAddEquiv.symm
          (∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m))) := by
  obtain ⟨hfin, hvan⟩ := WeilConjectures.TraceFormula.ModEll.modEllHyp ℓ p k d X f inferInstance inferInstance hproj hℓ
  let Lm := WeilConjectures.TraceFormula.Lam.geomModelU ℓ p f (2 * d) hvan
  have hL := WeilConjectures.TraceFormula.Glue.nonempty_levelLift Lm (2 * d) hfin hvan
  let Lf : ∀ ν, WeilConjectures.TraceFormula.Glue.LevelLift (Lm.L ν) (Lm.F ν) (2 * d) := fun ν ↦ Classical.choice (hL ν)
  obtain ⟨M, hM⟩ := WeilConjectures.TraceFormula.Glue.exists_perfectModel_of_lifts Lm (2 * d) Lf
  refine ⟨M, fun ν m _ ↦ ?_⟩
  rw [hM ν m]
  have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨e, he⟩ := hB ν
  let P := (Lf ν).P
  -- le modèle libre, composé à l'inclusion du tronqué
  let u : ∀ i, P.C.toCx.X i →ₗ[ZMod (ℓ ^ (ν + 1))] (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν).X i := fun i ↦
    (WeilConjectures.TraceFormula.Lam.truncι (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν) (2 * d) i).comp (P.u i)
  have hu : WeilConjectures.TraceFormula.Model.Cx.IsChain P.C.toCx (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν) u :=
    P.hu.comp (WeilConjectures.TraceFormula.Lam.isChain_truncι (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν) (2 * d))
  have hq : WeilConjectures.TraceFormula.Model.Cx.IsQIso P.C.toCx (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν) u :=
    WeilConjectures.TraceFormula.Model.Cx.IsQIso.comp P.hu (WeilConjectures.TraceFormula.Lam.isChain_truncι (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν) (2 * d)) P.hq
      (WeilConjectures.TraceFormula.Lam.isQIso_truncι (WeilConjectures.TraceFormula.Lam.GL_van ℓ (2 * d) hvan ν))
  have hφu : WeilConjectures.TraceFormula.Model.Cx.Htp P.C.toCx (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν)
      (fun i ↦ (u i).comp (WeilConjectures.TraceFormula.Model.lin (C := P.C) (D := P.C) (Lf ν).φ i))
      fun i ↦ (WeilConjectures.TraceFormula.Lam.GF ℓ (WeilConjectures.TraceFormula.Noether.frobAut p f).hom ν i).comp (u i) :=
    ((Lf ν).φ_htp.comp_left (WeilConjectures.TraceFormula.Lam.isChain_truncι (WeilConjectures.TraceFormula.Lam.GLz ℓ (WeilConjectures.Etale.geom f) ν) (2 * d))).congr
      (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hT := WeilConjectures.TraceFormula.Glue.hasDerivedTrace_of_lift (K := WeilConjectures.TraceFormula.Lam.GK ℓ (WeilConjectures.Etale.geom f) ν) (hK := WeilConjectures.TraceFormula.Glue.GK_killedZ ℓ (WeilConjectures.Etale.geom f) ν)
    (WeilConjectures.TraceFormula.Glue.GK_isZero_neg ℓ (WeilConjectures.Etale.geom f) ν) (WeilConjectures.TraceFormula.Lam.frobMap ℓ (WeilConjectures.TraceFormula.Noether.frobAut p f).hom ν)
    (WeilConjectures.TraceFormula.Lam.GF ℓ (WeilConjectures.TraceFormula.Noether.frobAut p f).hom ν) (fun _ _ ↦ rfl) P.r_eq_zero u hu hq (Lf ν).φ_endo hφu
    (DerivedCategory.Plus.ι.map
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius (ℓ ^ (ν + 1)) p f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X)))
    e he m
  have hpow : WeilConjectures.CurveTrace.Trace.compactFrobenius (ℓ ^ (ν + 1)) p f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X) m =
      (End.of (DerivedCategory.Plus.ι.map
        (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius (ℓ ^ (ν + 1)) p f (𝟙 X) (WeilConjectures.CurveTrace.Trace.constPlus (ℓ ^ (ν + 1)) X)))) ^ m :=
    map_pow (DerivedCategory.Plus.ι.mapEnd _) _ m
  rw [hpow]
  exact hT

end Level

end WeilConjectures.TraceFormula.Glue

end

end
