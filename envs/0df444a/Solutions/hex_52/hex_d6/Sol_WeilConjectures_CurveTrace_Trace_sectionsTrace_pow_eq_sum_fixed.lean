-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.sectionsTrace_pow_eq_sum_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:11:38.293487+00:00
-- url     : https://prove2.me/submissions/6b446719-b3fe-4ecc-bbcc-423872632da6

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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_57.hex_78.Def_WeilConjectures_CurveTrace_PerfectFinitePointDirectSumOperator
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_62.hex_94.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy1
import Definitions.hex_78.hex_df.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy2
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_b3.hex_9d.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearModules
import Definitions.hex_2f.hex_66.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearSections
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_bb.hex_ce.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_82.hex_ac.Def_WeilConjectures_CurveTrace_PerfectParallelNativeClosedPointsPowers
import Definitions.hex_8d.hex_3d.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
import Definitions.hex_ee.hex_b1.Def_WeilConjectures_CurveTrace_PerfectPointReparametrization
import Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_64.hex_e5.Def_WeilConjectures_CurveTrace_TracePointRat
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
import Definitions.hex_4a.hex_c9.Def_WeilConjectures_TraceFormula_NoetherCountFrob
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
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
import Theorems.hex_4a.hex_2c.Thm_WeilConjectures_CurveTrace_finitePointDirectSumPullback_pow_diagonal_zero
import Theorems.hex_61.hex_c9.Thm_WeilConjectures_CurveTrace_finitePointGlobalSectionsEquiv_germ
import Theorems.hex_9a.hex_ca.Thm_WeilConjectures_CurveTrace_globalSectionsGerm_pullback
import Theorems.hex_56.hex_54.Thm_WeilConjectures_CurveTrace_hsTrace_eq_sum_diagonal_blocks
import Theorems.hex_55.hex_68.Thm_WeilConjectures_TraceFormula_Noether_bijective_pointsToFixed
import Theorems.hex_bd.hex_f7.Thm_WeilConjectures_TraceFormula_Noether_finite_fixedField_sigmaPow
import Theorems.hex_7b.hex_ad.Thm_WeilConjectures_TraceFormula_Noether_natCard_fixedField_sigmaPow_le
import Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.tpDecEq
attribute [local instance] WeilConjectures.CurveTrace.Trace.tpFintype
attribute [local instance] WeilConjectures.CurveTrace.fibre_additive
attribute [local instance] WeilConjectures.CurveTrace.finitePointOperatorDecidableEq
attribute [local instance] WeilConjectures.CurveTrace.pointPowerDecidableEq

section

noncomputable section

set_option autoImplicit false

open LinearMap

open scoped DirectSum

namespace WeilConjectures.CurveTrace

variable {R B : Type*} [Ring R] [AddCommGroup B] [Module R B]
  [Module.Finite R B] [Module.Projective R B]

variable {ι : Type*} [Fintype ι] (P : ι → Type*)
  [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
  (j : ∀ i, P i →ₗ[R] B) (p : ∀ i, B →ₗ[R] P i)
  (hid : ∑ i, (j i).comp (p i) = LinearMap.id)

theorem _root_.WeilConjectures.CurveTrace.hsTrace_directSum [DecidableEq ι] (b : (⨁ i, P i) →ₗ[R] (⨁ i, P i)) :
    WeilConjectures.CurveTrace.hsTrace b = ∑ i, WeilConjectures.CurveTrace.hsTrace (((DirectSum.component R ι P i).comp b).comp (DirectSum.lof R ι P i)) := by
  classical
  apply WeilConjectures.CurveTrace.hsTrace_eq_sum_diagonal_blocks P (DirectSum.lof R ι P) (DirectSum.component R ι P)
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
  exact DirectSum.sum_univ_of x

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

open scoped DirectSum

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.fibre_additive

variable (K : Type) [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (T : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hT : n • 𝟙 T = 0)

theorem _root_.WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv_component
    (x : WeilConjectures.CurveTrace.finitePointSectionsModule T n hT) (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) :
    (WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g T n hT x) t = WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv K g T x t := by
  simp only [WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv, LinearEquiv.trans_apply]
  rfl

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X)

variable {F} {H : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (a : F ⟶ H)

theorem _root_.WeilConjectures.CurveTrace.globalSectionsGerm_naturality :
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.map a ≫ WeilConjectures.CurveTrace.globalSectionsGerm s H =
      WeilConjectures.CurveTrace.globalSectionsGerm s F ≫ (Scheme.pointSmallEtale s).sheafFiber.map a := by
  dsimp only [WeilConjectures.CurveTrace.globalSectionsGerm]
  rw [← Category.assoc, WeilConjectures.CurveTrace.globalSectionsIso_naturality, Category.assoc,
    ← (Scheme.pointSmallEtale s).toPresheafFiber_naturality, ← Category.assoc]
  rfl

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (e : Spec (.of Ω) ≅ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ X)

theorem _root_.WeilConjectures.CurveTrace.pointReparamSheafIso_germ (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X)
    (V : X.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x F.obj ≫ (WeilConjectures.CurveTrace.pointReparamSheafIso e s).hom.app F =
    (Scheme.pointSmallEtale (e.hom ≫ s)).toPresheafFiber V (WeilConjectures.CurveTrace.pointReparamEquiv e s V x) F.obj := by
  change _ ≫ ((WeilConjectures.Etale.pointIsoOfFiberIso _ _ (WeilConjectures.CurveTrace.pointReparamFiberIso e s)).inv.presheafFiber).app F.obj = _
  exact (Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc
    (A := Ab.{1}) (P := F.obj) _ _ V x

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (e : Spec (.of Ω) ≅ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ X)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X)

theorem _root_.WeilConjectures.CurveTrace.globalSectionsGerm_reparametrization :
    WeilConjectures.CurveTrace.globalSectionsGerm s F ≫ (WeilConjectures.CurveTrace.pointReparamSheafIso e s).hom.app F =
      WeilConjectures.CurveTrace.globalSectionsGerm (e.hom ≫ s) F := by
  dsimp only [WeilConjectures.CurveTrace.globalSectionsGerm]
  rw [Category.assoc, WeilConjectures.CurveTrace.pointReparamSheafIso_germ]
  rfl

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g]
  (f : Z ≅ Z) (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)
  (F H : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ⟶ H)

theorem _root_.WeilConjectures.CurveTrace.finitePointSectionPullback_germ (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) :
    WeilConjectures.CurveTrace.finitePointSectionPullback f F H a ≫ WeilConjectures.CurveTrace.globalSectionsGerm t.val H =
      WeilConjectures.CurveTrace.globalSectionsGerm (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t).val F ≫
        WeilConjectures.CurveTrace.finitePointSemilinearStalkMap g f β hf F H a t := by
  have hr : WeilConjectures.CurveTrace.globalSectionsGerm (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t).val F ≫
      (WeilConjectures.CurveTrace.pointReparamSheafIso β.symm (t.val ≫ f.hom)).inv.app F =
      WeilConjectures.CurveTrace.globalSectionsGerm (t.val ≫ f.hom) F := by
    apply (cancel_mono ((WeilConjectures.CurveTrace.pointReparamSheafIso β.symm (t.val ≫ f.hom)).hom.app F)).1
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (WeilConjectures.CurveTrace.globalSectionsGerm_reparametrization β.symm (t.val ≫ f.hom) F).symm
  dsimp only [WeilConjectures.CurveTrace.finitePointSectionPullback, WeilConjectures.CurveTrace.finitePointSemilinearStalkMap]
  rw [Category.assoc, WeilConjectures.CurveTrace.globalSectionsGerm_naturality, ← Category.assoc,
    ← WeilConjectures.CurveTrace.globalSectionsGerm_pullback, ← hr]
  simp only [Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.finitePointSectionPullback_coordinates
    (x : ToType (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.obj F))
    (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) :
    WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv K g H (WeilConjectures.CurveTrace.finitePointSectionPullback f F H a x) t =
      WeilConjectures.CurveTrace.finitePointSemilinearStalkMap g f β hf F H a t
        (WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv K g F x (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t)) := by
  rw [WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv_germ, WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv_germ]
  exact ConcreteCategory.congr_hom (WeilConjectures.CurveTrace.finitePointSectionPullback_germ g f β hf F H a t) x

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g]
  (f : Z ≅ Z) (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)
  (F H : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hF : n • 𝟙 F = 0) (hH : n • 𝟙 H = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ⟶ H)

theorem _root_.WeilConjectures.CurveTrace.finitePointSectionPullbackLinear_coordinates
    (x : WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) :
    (WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g H n hH (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F H n hF hH a x)) t =
      WeilConjectures.CurveTrace.finitePointSemilinearStalkLinear g f β hf F H n hF hH a t
        ((WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g F n hF x) (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t)) := by
  simp only [WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv_component]
  exact WeilConjectures.CurveTrace.finitePointSectionPullback_coordinates g f β hf F H a x t

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

open scoped DirectSum

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Z ≅ Z)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hF : n • 𝟙 F = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ⟶ F)

variable (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)

theorem _root_.WeilConjectures.CurveTrace.finitePointDirectSumPullback_coordinates
    (y : ⨁ t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))), WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t)
    (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) :
    (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hF a y) t =
      WeilConjectures.CurveTrace.finitePointSemilinearStalkLinear g f β hf F F n hF hF a t
        (y (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t)) := by
  change ((WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g F n hF)
    (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hF hF a
      ((WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g F n hF).symm y))) t = _
  have h := WeilConjectures.CurveTrace.finitePointSectionPullbackLinear_coordinates g f β hf F F n hF hF a
    ((WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g F n hF).symm y) t
  simpa only [LinearEquiv.apply_symm_apply] using h

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

open scoped DirectSum

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

theorem _root_.WeilConjectures.CurveTrace.directSum_lof_component_cast {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι]
    (P : ι → ModuleCat.{1} R) (i j : ι) (h : i = j) (x : P j) :
    (DirectSum.lof R ι (fun k => (P k : Type 1)) j x) i =
      (eqToHom (congrArg P h.symm)).hom x := by
  subst j
  change DirectSum.component R ι (fun k => (P k : Type 1)) i
    (DirectSum.lof R ι (fun k => (P k : Type 1)) i x) = _
  simp [DirectSum.component.of]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

open scoped DirectSum

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Aut Z)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hnF : n • 𝟙 F = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ≅ F)
  (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)


theorem _root_.WeilConjectures.CurveTrace.finitePointDirectSumPullback_pow_coordinates (r : ℕ)
    (y : ⨁ t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))), WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF t)
    (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) :
    (((WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hnF a.hom) ^ r) y) t =
      WeilConjectures.CurveTrace.finitePointStalkPower g f F n hnF a β hf r t
        (y ((WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r] t)) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply,
      WeilConjectures.CurveTrace.finitePointDirectSumPullback_coordinates g f F n hnF a.hom β hf, ih]
    rfl

theorem _root_.WeilConjectures.CurveTrace.finitePointDirectSumPullback_pow_diagonal_fixed (r : ℕ)
    (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))))
    (ht : (WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r] t = t) :
    ((DirectSum.component (ZMod n) _ (fun s => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF s : Type 1)) t).comp
      ((WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hnF a.hom) ^ r)).comp
      (DirectSum.lof (ZMod n) _ (fun s => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF s : Type 1)) t) =
    WeilConjectures.CurveTrace.finitePointFixedStalkPower g f F n hnF a β hf r t ht := by
  ext x
  change (((WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hnF a.hom) ^ r)
    (DirectSum.lof (ZMod n) _ (fun s => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF s : Type 1)) t x)) t = _
  rw [WeilConjectures.CurveTrace.finitePointDirectSumPullback_pow_coordinates g f F n hnF a β hf]
  exact congrArg (WeilConjectures.CurveTrace.finitePointStalkPower g f F n hnF a β hf r t)
    (WeilConjectures.CurveTrace.directSum_lof_component_cast (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF)
      ((WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r] t) t ht x)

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

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Generic

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Aut Z)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) [NeZero n] (hnF : n • 𝟙 F = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ≅ F)
  (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)

theorem _root_.solution
    [∀ t, Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF t)]
    [∀ t, Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF t)]
    [Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hnF)]
    [Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointSectionsModule F n hnF)] (r : ℕ) :
    WeilConjectures.CurveTrace.hsTrace ((WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hnF hnF a.hom) ^ r) =
      ∑ t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))),
        if ht : (WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r] t = t then
          WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointFixedStalkPower g f F n hnF a β hf r t ht) else 0 := by
  let e := WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g F n hnF
  let S := WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hnF hnF a.hom
  have hp : (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hnF a.hom) ^ r =
      (e.toLinearMap.comp (S ^ r)).comp e.symm.toLinearMap :=
    (e.conjRingEquiv.map_pow S r).symm
  calc
    _ = WeilConjectures.CurveTrace.hsTrace ((WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hnF a.hom) ^ r) := by
      rw [hp]
      exact (WeilConjectures.CurveTrace.hsTrace_conj e (S ^ r)).symm
    _ = _ := by
      rw [WeilConjectures.CurveTrace.hsTrace_directSum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : (WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r] t = t
      · rw [dif_pos ht, WeilConjectures.CurveTrace.finitePointDirectSumPullback_pow_diagonal_fixed g f F n hnF a β hf r t ht]
      · rw [dif_neg ht, WeilConjectures.CurveTrace.finitePointDirectSumPullback_pow_diagonal_zero g f F n hnF a β hf r t ht,
          WeilConjectures.CurveTrace.hsTrace_zero]

end Generic

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

open WeilConjectures.TraceFormula.Noether (extEmb sigmaPow frobPerm_iterate_fst sigmaPow_extEmb
  extEmb_algebraMap spec_comp_injective pointsToFixed bijective_pointsToFixed fixedField
  finite_fixedField_sigmaPow natCard_fixedField_sigmaPow_le natCard_extension_eq)

section Bijection

end Bijection

section PointModel

end PointModel

section LocalTerm

end LocalTerm

open EtalePointExtension

open WeilConjectures.TraceFormula.Noether (sigmaPow_apply)

end WeilConjectures.CurveTrace.Trace

end

end
