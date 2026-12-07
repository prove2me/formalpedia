-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.traceIdentityAt_finite_sheaf
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:33:21.436071+00:00
-- url     : https://prove2.me/submissions/d57e841e-b883-4573-88c3-94be7951bf04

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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_0a.hex_dc.Def_WeilConjectures_CurveTrace_PerfectFinitePointSectionsProjective
import Definitions.hex_b3.hex_9d.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearModules
import Definitions.hex_2f.hex_66.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearSections
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
import Definitions.hex_1d.hex_b7.Def_WeilConjectures_CurveTrace_TracePointAux
import Definitions.hex_70.hex_14.Def_WeilConjectures_CurveTrace_TracePointAuxHeavy
import Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections
import Definitions.hex_0d.hex_fc.Def_WeilConjectures_CurveTrace_TraceSectionsPullback
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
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
import Theorems.hex_dc.hex_37.Thm_WeilConjectures_CurveTrace_CompactFrobenius_nativeOriginalCompactFrobenius_naturality
import Theorems.hex_f4.hex_d0.Thm_WeilConjectures_CurveTrace_Trace_pointStrictFrobenius_f
import Theorems.hex_d3.hex_73.Thm_WeilConjectures_CurveTrace_Trace_point_hasDerivedTrace_pow
import Theorems.hex_86.hex_75.Thm_WeilConjectures_CurveTrace_Trace_sectionPullback_iso_conj
import Theorems.hex_a9.hex_0a.Thm_WeilConjectures_CurveTrace_Trace_sectionPullback_pow_trace_eq_fixedPointTrace
import Theorems.hex_68.hex_b5.Thm_WeilConjectures_CurveTrace_Trace_sectionsPullback_forget
import Theorems.hex_04.hex_ee.Thm_WeilConjectures_CurveTrace_Trace_shriekPull_flatStalks_general
import Theorems.hex_1c.hex_92.Thm_WeilConjectures_CurveTrace_Trace_shriek_stalk_isZero_outside
import Theorems.hex_f6.hex_b5.Thm_WeilConjectures_CurveTrace_constructible_stalk_finite
import Theorems.hex_f0.hex_de.Thm_WeilConjectures_TraceFormula_Additivity_perfectTrace_unique
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.fibreAdditiveAux
attribute [local instance] WeilConjectures.CurveTrace.Trace.pointSectionsUnitIsIsoFrob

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

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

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

theorem _root_.WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ)
    [NeZero r] (h : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j K r) : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j L r := by
  have hT : WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j K r = WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j L r := by
    refine finsum_congr fun x ↦ ?_
    exact WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ ((WeilConjectures.CurveTrace.Trace.pullbackPlus n x.1).mapIso e) 1
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt at h ⊢
  rw [← hT]
  exact h.of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Frobenius

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Frobenius

section FrobeniusPow

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end FrobeniusPow

section StalkGeneral

variable (n : ℕ) {V Y W : Scheme.{0}} (i : V ⟶ Y) [IsOpenImmersion i] (π : V ⟶ W)


theorem _root_.WeilConjectures.CurveTrace.Trace.exists_factor_of_mem {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
    (v : V) (hv : i v = s default) : ∃ t, s = t ≫ i := by
  have hr : Set.range s ⊆ Set.range i := by
    rintro _ ⟨y, rfl⟩
    refine ⟨v, ?_⟩
    rw [Subsingleton.elim y default]
    exact hv
  exact ⟨IsOpenImmersion.lift i s hr, (IsOpenImmersion.lift_fac i s hr).symm⟩

theorem _root_.WeilConjectures.CurveTrace.Trace.shriekPull_stalk_finite_general (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n)
    (hc : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y) :
    Finite ((WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek i n).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π).obj F)))) := by
  by_cases h : ∃ v, i v = s default
  · obtain ⟨v, hv⟩ := h
    obtain ⟨t, rfl⟩ := WeilConjectures.CurveTrace.Trace.exists_factor_of_mem i s v hv
    have := WeilConjectures.CurveTrace.constructible_stalk_finite _ hc (t ≫ π)
    exact Finite.of_equiv _ (WeilConjectures.CurveTrace.Trace.shriekPullStalkIso n i π t F).symm.addCommGroupIsoToAddEquiv.toEquiv
  · push_neg at h
    have hz := (WeilConjectures.CurveTrace.Trace.shriek_stalk_isZero_outside i s h
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor V n).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π).obj F))).of_iso
        ((WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriekForgetIso i n).app _))
    exact @Finite.of_subsingleton _ (AddCommGrpCat.subsingleton_of_isZero hz)

end StalkGeneral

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

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudePointStrict

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]


theorem _root_.WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_naturality {Z Z' : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n} (w : Z ⟶ Z') :
    (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).map
        ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map w))) ≫
      WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z') =
    WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z) ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map w)) := by
  have h1 := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (inv (WeilConjectures.Etale.tauSigma p c))).inv.naturality
    ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map w))
  have h2 := (WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).naturality w
  simp only [Functor.comp_map] at h1 h2
  unfold WeilConjectures.CurveTrace.Trace.betaAb
  rw [reassoc_of% h1, ← Functor.map_comp, h2, Functor.map_comp, Category.assoc]
  rfl


theorem _root_.WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_iso {Z Z' : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n} (e : Z ≅ Z') :
    (FiniteFields.Etale.smallEtalePullback (inv (WeilConjectures.Etale.tauSigma p c))).map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso
        ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).inv ≫
      WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z) ≫
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
          ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
    WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app Z') := by
  have hD := WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_naturality n p c j e.hom
  have hU : ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).map
        ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).map e.hom)) := rfl
  rw [hU, ← hD]
  exact Iso.map_inv_hom_id_assoc _ _ _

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

end ClaudePointConst

section ClaudeConj

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.hsTrace_pow_of_conj {M N : Type*} [AddCommGroup M] [Module (ZMod n) M] [AddCommGroup N]
    [Module (ZMod n) N] [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]
    [Module.Finite (ZMod n) N] [Module.Projective (ZMod n) N] (e : M ≃ₗ[ZMod n] N)
    (φ : Module.End (ZMod n) M) (ψ : Module.End (ZMod n) N)
    (h : (e.toLinearMap.comp φ).comp e.symm.toLinearMap = ψ) (r : ℕ) :
    WeilConjectures.CurveTrace.hsTrace (φ ^ r) = WeilConjectures.CurveTrace.hsTrace (ψ ^ r) := by
  rw [← h]
  have hp : ((e.toLinearMap.comp φ).comp e.symm.toLinearMap) ^ r =
      (e.toLinearMap.comp (φ ^ r)).comp e.symm.toLinearMap :=
    (e.conjRingEquiv.map_pow φ r).symm
  rw [hp]
  exact (WeilConjectures.CurveTrace.hsTrace_conj e (φ ^ r)).symm

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.sectionsPullback_conj {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ] (S : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)
    (β : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).obj S ⟶ S) :
    ((WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n S).toLinearMap.comp
        ((WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n σ).hom.app S ≫ (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).map β).hom).comp
        (WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n S).symm.toLinearMap =
      WeilConjectures.CurveTrace.finitePointSectionPullbackLinear (asIso σ) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S)
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed Y n S) (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed Y n S) (WeilConjectures.CurveTrace.Trace.betaAb n σ β) := by
  refine LinearMap.ext fun x => ?_
  have h := ConcreteCategory.congr_hom (WeilConjectures.CurveTrace.Trace.sectionsPullback_forget n σ S β)
    ((WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n S).symm x)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  have hx : (WeilConjectures.CurveTrace.CoefficientComplex.nativeSectionsForgetToHomIso Y n).hom.app S ((WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n S).symm x) =
      x := (WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n S).apply_symm_apply x
  refine h.trans ?_
  exact congrArg (ConcreteCategory.hom (WeilConjectures.CurveTrace.finitePointSectionPullback (asIso σ)
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj S) (WeilConjectures.CurveTrace.Trace.betaAb n σ β))) hx

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.hom_endPow_f {C : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ} (φ : C ⟶ C) (q : ℤ) (r : ℕ) :
    ((WeilConjectures.CurveTrace.Trace.endPow φ r).f q).hom = (φ.f q).hom ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs : WeilConjectures.CurveTrace.Trace.endPow φ (r + 1) = φ ≫ WeilConjectures.CurveTrace.Trace.endPow φ r := by
      unfold WeilConjectures.CurveTrace.Trace.endPow
      rw [pow_succ, End.mul_def]
    rw [hs, HomologicalComplex.comp_f, ModuleCat.hom_comp, ih, pow_succ, Module.End.mul_eq_comp]

end ClaudeConj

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

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudeSheafAssembly

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000 in
theorem _root_.solution (hn : n.Coprime p) {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ))
    [IsFinite c] (j : W ⟶ Z) [IsOpenImmersion j] (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n)
    (hc : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F))
    (hf : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed W n F)) (r : ℕ) [NeZero r] :
    WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n F) r := by
  haveI : IsFinite (WeilConjectures.Etale.geomToSpec c) := inferInstance
  refine WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_iso n p c j (WeilConjectures.CurveTrace.Trace.singlePlusIsoPlusOf n F).symm r ?_
  -- le complexe `F[0]` et l'identification de son terme de degré `0`
  let e₀ : ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0 ≅ F :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F
  -- tiges et sections de `ι'_! π'^* F`
  have hfl := WeilConjectures.CurveTrace.Trace.shriekPull_flatStalks_general n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) F hf
  haveI hfin : ∀ t, Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ)
      (WeilConjectures.Etale.geomToSpec c) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t) := fun t => by
    have : Finite (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ) (WeilConjectures.Etale.geomToSpec c)
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t) := by
      change Finite ((WeilConjectures.Etale.sf (Scheme.pointSmallEtale t.val)).obj
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)))
      exact WeilConjectures.CurveTrace.Trace.shriekPull_stalk_finite_general n _ _ F hc t.val
    exact Module.Finite.of_finite
  haveI hproj : ∀ t, Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ)
      (WeilConjectures.Etale.geomToSpec c) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t) := fun t => by
    let : Module.Flat (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ) (WeilConjectures.Etale.geomToSpec c)
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t) := hfl (AlgebraicClosure κ) t.val
    let : Module.FinitePresentation (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ)
        (WeilConjectures.Etale.geomToSpec c) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t) :=
      (Module.finitePresentation_iff_finite (ZMod n) _).2 (hfin t)
    exact Module.Flat.projective_of_finitePresentation
  haveI hS₁ := WeilConjectures.CurveTrace.finitePointSections_moduleFinite (WeilConjectures.Etale.geomToSpec c)
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F))
  haveI hS₂ := WeilConjectures.CurveTrace.finitePointSections_moduleProjective (WeilConjectures.Etale.geomToSpec c)
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F))
  -- le terme de degré `0`
  let u₀ := (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
    ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e₀))
  let E₀ := WeilConjectures.CurveTrace.Trace.sectionsIsoLinearEquiv n
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j
      (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0)))
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) u₀
  haveI hT₁ : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j
        (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j
        (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0)))) :=
    Module.Finite.equiv E₀.symm
  haveI hT₂ : Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j
        (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j
        (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0)))) :=
    Module.Projective.of_equiv' E₀.symm
  haveI hΓ₁ : Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))) :=
    Module.Finite.equiv (WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n _).symm
  haveI hΓ₂ : Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).obj
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))) :=
    Module.Projective.of_equiv' (WeilConjectures.CurveTrace.Trace.nativeSectionsLinearEquiv n _).symm
  -- le modèle est concentré en degré `0`
  have hz : ∀ q : ℤ, q ≠ 0 → Subsingleton
      (((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
        (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0)).obj.X q) :=
    fun q hq => ModuleCat.subsingleton_of_isZero ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections _ n).map_isZero
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek _ n).map_isZero ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n _).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ q hq))))
  haveI hfq : ∀ q, Module.Finite (ZMod n) (((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0)).obj.X q) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      exact hΓ₁
    · haveI := hz q hq
      exact Module.Finite.of_finite
  haveI hpq : ∀ q, Module.Projective (ZMod n) (((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0)).obj.X q) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      exact hΓ₂
    · haveI := hz q hq
      infer_instance
  have hb : WeilConjectures.CurveTrace.IsBounded (((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.shriekPullPlus n c j ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0)).obj) :=
    ⟨{0}, fun q hq => hz q (by simpa only [Finset.mem_singleton] using hq)⟩
  have hT := WeilConjectures.CurveTrace.Trace.point_hasDerivedTrace_pow n p c j ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0
    (hf := hfq) (hp := hpq) hb r
  -- la valeur de la trace
  have hFP : WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j (WeilConjectures.CurveTrace.Trace.plusOf n ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0) r =
      WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n F) r := by
    refine finsum_congr fun x ↦ ?_
    exact WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ ((WeilConjectures.CurveTrace.Trace.pullbackPlus n x.1).mapIso (WeilConjectures.CurveTrace.Trace.singlePlusIsoPlusOf n F).symm) 1
  have hval : WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.endPow (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j
      ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0).hom r) =
      WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j (WeilConjectures.CurveTrace.Trace.plusOf n ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0) r := by
    rw [hFP, WeilConjectures.CurveTrace.altTrace_eq_sum (WeilConjectures.CurveTrace.Trace.endPow (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j
      ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0).hom r) {0}
      (fun q hq => hz q (by simpa only [Finset.mem_singleton] using hq))]
    simp only [Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_zsmul, WeilConjectures.CurveTrace.degTrace]
    have hpow := WeilConjectures.CurveTrace.Trace.hom_endPow_f n (WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j
      ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0).hom 0 r
    have hφ := WeilConjectures.CurveTrace.Trace.pointStrictFrobenius_f n p c j ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0 0
    have hφ' : ((WeilConjectures.CurveTrace.Trace.pointStrictFrobenius n p c j
        ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F) 0).hom.f 0).hom =
        ((WeilConjectures.CurveTrace.CompactFrobenius.nativeSectionsPullbackIso n (inv (WeilConjectures.Etale.tauSigma p c))).hom.app
          (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0)) ≫
          (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).map ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app
            (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))).hom :=
      congrArg ModuleCat.Hom.hom hφ
    refine (congrArg WeilConjectures.CurveTrace.hsTrace (hpow.trans (congrArg (· ^ r) hφ'))).trans ?_
    refine (WeilConjectures.CurveTrace.Trace.hsTrace_pow_of_conj n _ _ _ (WeilConjectures.CurveTrace.Trace.sectionsPullback_conj n (inv (WeilConjectures.Etale.tauSigma p c))
      (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))
      ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app (((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) 0).obj F).X 0))) r).trans ?_
    refine (WeilConjectures.CurveTrace.Trace.hsTrace_pow_of_conj n _ _ _ (WeilConjectures.CurveTrace.Trace.sectionPullback_iso_conj n (asIso (inv (WeilConjectures.Etale.tauSigma p c)))
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n _) (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed _ n _) _ _ _ (WeilConjectures.CurveTrace.Trace.betaAb_shriekPullBeta_iso n p c j e₀)) r).trans ?_
    exact WeilConjectures.CurveTrace.Trace.sectionPullback_pow_trace_eq_fixedPointTrace n p c j F hc hf r
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt
  rw [← hval]
  exact hT

end ClaudeSheafAssembly

end WeilConjectures.CurveTrace.Trace

end

end
