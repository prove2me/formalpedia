-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.fixedStalkPower_trace_galActInv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:11:38.642609+00:00
-- url     : https://prove2.me/submissions/1a9a5334-937f-4ba3-baa5-418c2fdee6fc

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
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_2f.hex_66.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearSections
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_82.hex_ac.Def_WeilConjectures_CurveTrace_PerfectParallelNativeClosedPointsPowers
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
import Definitions.hex_93.hex_b9.Def_WeilConjectures_CurveTrace_TracePointDescent
import Definitions.hex_64.hex_e5.Def_WeilConjectures_CurveTrace_TracePointRat
import Definitions.hex_fc.hex_8e.Def_WeilConjectures_CurveTrace_TracePointStalk
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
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
import Theorems.hex_9e.hex_40.Thm_WeilConjectures_CurveTrace_EtalePointExtension_sheafFiberPullbackIso_sheafIso
import Theorems.hex_f5.hex_72.Thm_WeilConjectures_CurveTrace_EtalePointExtension_stalkPowerCat_desc
import Theorems.hex_af.hex_1a.Thm_WeilConjectures_CurveTrace_EtalePointExtension_stalkPowerCat_iso
import Theorems.hex_36.hex_d8.Thm_WeilConjectures_CurveTrace_Trace_descPow_descended
import Theorems.hex_83.hex_d3.Thm_WeilConjectures_CurveTrace_Trace_shriekPullDescentIso_beta
import Theorems.hex_55.hex_68.Thm_WeilConjectures_TraceFormula_Noether_bijective_pointsToFixed
import Theorems.hex_bd.hex_f7.Thm_WeilConjectures_TraceFormula_Noether_finite_fixedField_sigmaPow
import Theorems.hex_7b.hex_ad.Thm_WeilConjectures_TraceFormula_Noether_natCard_fixedField_sigmaPow_le
import Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.EtalePointExtension.fibreAdditiveTPS
attribute [local instance] WeilConjectures.CurveTrace.Trace.tpDecEq
attribute [local instance] WeilConjectures.CurveTrace.Trace.tpFintype

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.EtalePointExtension

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω K L : Type} [Field Ω] [IsSepClosed Ω] [Field K] [IsSepClosed K]
  [Field L] [IsSepClosed L]

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.stalkLin_comp {Ω₁ Ω₂ Ω₃ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    [Field Ω₃] [IsSepClosed Ω₃] {X₁ X₂ X₃ : Scheme.{0}} {s₁ : Spec (.of Ω₁) ⟶ X₁}
    {s₂ : Spec (.of Ω₂) ⟶ X₂} {s₃ : Spec (.of Ω₃) ⟶ X₃} {T₁ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₁}
    {T₂ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₂} {T₃ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₃} (n : ℕ) (h₁ : n • 𝟙 T₁ = 0)
    (h₂ : n • 𝟙 T₂ = 0) (h₃ : n • 𝟙 T₃ = 0)
    (φ : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ⟶ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂)
    (ψ : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂ ⟶ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₃)).obj T₃) :
    WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₁ h₃ (φ ≫ ψ) = (WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₂ h₃ ψ).comp (WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₁ h₂ φ) := rfl

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv_toLinearMap {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂]
    [IsSepClosed Ω₂] {X₁ X₂ : Scheme.{0}} {s₁ : Spec (.of Ω₁) ⟶ X₁} {s₂ : Spec (.of Ω₂) ⟶ X₂}
    {T₁ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₁} {T₂ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₂} (n : ℕ) (h₁ : n • 𝟙 T₁ = 0)
    (h₂ : n • 𝟙 T₂ = 0)
    (e : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ≅ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂) :
    (WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv n h₁ h₂ e).toLinearMap = WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₁ h₂ e.hom := rfl

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv_symm_toLinearMap {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂]
    [IsSepClosed Ω₂] {X₁ X₂ : Scheme.{0}} {s₁ : Spec (.of Ω₁) ⟶ X₁} {s₂ : Spec (.of Ω₂) ⟶ X₂}
    {T₁ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₁} {T₂ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₂} (n : ℕ) (h₁ : n • 𝟙 T₁ = 0)
    (h₂ : n • 𝟙 T₂ = 0)
    (e : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ≅ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂) :
    (WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv n h₁ h₂ e).symm.toLinearMap = WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₂ h₁ e.inv := rfl

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.sheafFiberPullbackIso_inv_sheafIso_inv {Y Y' : Scheme.{0}} (x : Y' ⟶ Y)
    (s₀ : Spec (.of Ω) ⟶ Y') (φ : Spec (.of K) ⟶ Spec (.of Ω)) (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s₀ φ).inv.app ((FiniteFields.Etale.smallEtalePullback x).obj H) ≫ (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).inv.app H =
      (WeilConjectures.Etale.sheafFiberPullbackIso x (φ ≫ s₀)).inv.app H ≫ (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (s₀ ≫ x) φ).inv.app H := by
  have hL := WeilConjectures.CurveTrace.EtalePointExtension.sheafFiberPullbackIso_sheafIso x s₀ φ H
  calc (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s₀ φ).inv.app ((FiniteFields.Etale.smallEtalePullback x).obj H) ≫ (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).inv.app H
        = (WeilConjectures.Etale.sheafFiberPullbackIso x (φ ≫ s₀)).inv.app H ≫ (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (s₀ ≫ x) φ).inv.app H ≫
          ((WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (s₀ ≫ x) φ).hom.app H ≫ (WeilConjectures.Etale.sheafFiberPullbackIso x (φ ≫ s₀)).hom.app H) ≫
          (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s₀ φ).inv.app ((FiniteFields.Etale.smallEtalePullback x).obj H) ≫
            (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).inv.app H := by
          simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    _ = (WeilConjectures.Etale.sheafFiberPullbackIso x (φ ≫ s₀)).inv.app H ≫ (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (s₀ ≫ x) φ).inv.app H := by
          rw [← hL]
          simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sf_map {s₁ s₂ : Spec (.of Ω) ⟶ X} (hs : s₁ = s₂) {T T' : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
    (g : T ⟶ T') :
    eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj T) hs) ≫
        (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).map g =
      (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).map g ≫
        eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj T') hs) := by
  subst hs
  simp

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sheafFiberPullbackIso_inv {Y Y' : Scheme.{0}} (x : Y' ⟶ Y)
    {s₁ s₂ : Spec (.of Ω) ⟶ Y'} (hs : s₁ = s₂) (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj ((FiniteFields.Etale.smallEtalePullback x).obj H)) hs) ≫
        (WeilConjectures.Etale.sheafFiberPullbackIso x s₂).inv.app H =
      (WeilConjectures.Etale.sheafFiberPullbackIso x s₁).inv.app H ≫
        eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale (s ≫ x))).obj H) hs) := by
  subst hs
  simp

end WeilConjectures.CurveTrace.EtalePointExtension

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.EtalePointExtension

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Stalk

variable {X : Scheme.{0}} {Ω K L : Type} [Field Ω] [IsSepClosed Ω] [Field K] [IsSepClosed K]
  [Field L] [IsSepClosed L]


theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sheafFiberPullbackIso_hom {Y Y' : Scheme.{0}} (x : Y' ⟶ Y)
    {s₁ s₂ : Spec (.of Ω) ⟶ Y'} (hs : s₁ = s₂) (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.Etale.sheafFiberPullbackIso x s₁).hom.app H ≫
        eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj ((FiniteFields.Etale.smallEtalePullback x).obj H)) hs) =
      eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale (s ≫ x))).obj H) hs) ≫
        (WeilConjectures.Etale.sheafFiberPullbackIso x s₂).hom.app H := by
  subst hs
  simp


theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.galActInv_naturality (s : Spec (.of Ω) ⟶ X) (φ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (h : φ ≫ s = s) {T T' : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (m : T ⟶ T') :
    WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ h T ≫ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).map m =
      (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).map m ≫ WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ h T' := by
  simp only [WeilConjectures.CurveTrace.EtalePointExtension.galActInv, Category.assoc]
  erw [← (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s φ).inv.naturality m]
  rw [← Category.assoc, ← Category.assoc]
  erw [WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sf_map h.symm m]


theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.galActInv_congr (s : Spec (.of Ω) ⟶ X) {φ₁ φ₂ : Spec (.of Ω) ⟶ Spec (.of Ω)}
    (hφ : φ₁ = φ₂) (h₁ : φ₁ ≫ s = s) (h₂ : φ₂ ≫ s = s) (T : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ₁ h₁ T = WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ₂ h₂ T := by
  subst hφ
  rfl


theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.galActInv_sheafFiberPullback {Y Y' : Scheme.{0}} (x : Y' ⟶ Y) (s₀ : Spec (.of Ω) ⟶ Y')
    (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s₀ = s₀) (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).hom.app H ≫ WeilConjectures.CurveTrace.EtalePointExtension.galActInv s₀ φ h ((FiniteFields.Etale.smallEtalePullback x).obj H) ≫
        (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).inv.app H =
      WeilConjectures.CurveTrace.EtalePointExtension.galActInv (s₀ ≫ x) φ (by rw [← Category.assoc, h]) H := by
  have key : WeilConjectures.CurveTrace.EtalePointExtension.galActInv s₀ φ h ((FiniteFields.Etale.smallEtalePullback x).obj H) ≫ (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).inv.app H =
      (WeilConjectures.Etale.sheafFiberPullbackIso x s₀).inv.app H ≫ WeilConjectures.CurveTrace.EtalePointExtension.galActInv (s₀ ≫ x) φ (by rw [← Category.assoc, h]) H := by
    simp only [WeilConjectures.CurveTrace.EtalePointExtension.galActInv, Category.assoc]
    erw [WeilConjectures.CurveTrace.EtalePointExtension.sheafFiberPullbackIso_inv_sheafIso_inv x s₀ φ H]
    rw [← Category.assoc (eqToHom _)]
    erw [WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sheafFiberPullbackIso_inv x h.symm H]
    simp only [Category.assoc]
  rw [key, Iso.hom_inv_id_app_assoc]


theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.galActInv_pullbackIso {Y Y' : Scheme.{0}} (x : Y' ⟶ Y) (s : Spec (.of Ω) ⟶ Y')
    (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s = s) (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y)
    {A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y'} (m : (FiniteFields.Etale.smallEtalePullback x).obj H ≅ A) :
    ((WeilConjectures.Etale.sheafFiberPullbackIso x s).app H ≪≫ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).mapIso m).inv ≫
        WeilConjectures.CurveTrace.EtalePointExtension.galActInv (s ≫ x) φ (by rw [← Category.assoc, h]) H ≫
        ((WeilConjectures.Etale.sheafFiberPullbackIso x s).app H ≪≫ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).mapIso m).hom =
      WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ h A := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [← WeilConjectures.CurveTrace.EtalePointExtension.galActInv_sheafFiberPullback x s φ h H]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [WeilConjectures.CurveTrace.EtalePointExtension.galActInv_naturality s φ h m.hom, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end Stalk

section Power

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Aut Z)
  (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.finitePointStalkPower_eq (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hnF : n • 𝟙 F = 0)
    (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ≅ F) (r : ℕ) :
    ∀ t, WeilConjectures.CurveTrace.finitePointStalkPower g f F n hnF a β hf r t =
      WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n hnF hnF (WeilConjectures.CurveTrace.EtalePointExtension.stalkPowerCat g f β hf F a r t) := by
  induction r with
  | zero => intro t; exact LinearMap.ext fun _ => rfl
  | succ r ih =>
    intro t
    refine LinearMap.ext fun x => ?_
    have hx := congrArg (fun L => L x) (ih (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t))
    exact congrArg (WeilConjectures.CurveTrace.finitePointSemilinearStalkMap g f β hf F F a.hom t).hom hx

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.finitePointFibreModule_eqToHom (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hnF : n • 𝟙 F = 0)
    {t₁ t₂ : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))} (h : t₁ = t₂) :
    (eqToHom (congrArg (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hnF) h)).hom =
      WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n hnF hnF (eqToHom (congrArg (fun s : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))) =>
        (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s.val)).obj F) h)) := by
  subst h
  exact LinearMap.ext fun _ => rfl

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.finitePointFixedStalkPower_eq (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hnF : n • 𝟙 F = 0)
    (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ≅ F) (r : ℕ) (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))))
    (ht : (WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r] t = t) :
    WeilConjectures.CurveTrace.finitePointFixedStalkPower g f F n hnF a β hf r t ht =
      WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n hnF hnF (eqToHom (congrArg (fun s : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))) =>
        (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s.val)).obj F) ht.symm) ≫ WeilConjectures.CurveTrace.EtalePointExtension.stalkPowerCat g f β hf F a r t) := by
  unfold WeilConjectures.CurveTrace.finitePointFixedStalkPower
  rw [WeilConjectures.CurveTrace.EtalePointExtension.finitePointStalkPower_eq, WeilConjectures.CurveTrace.EtalePointExtension.finitePointFibreModule_eqToHom g F n hnF ht.symm]
  rfl

variable {Y : Scheme.{0}} (π : Z ⟶ Y) (hσ : f.hom ≫ π = π) (B : FiniteFields.Etale.SmallEtaleAbelianSheaf Y)


theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.fixedStalkPower_desc (r : ℕ) (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))))
    (ht : (WeilConjectures.CurveTrace.finitePointPermutation g f β hf : _ → _)^[r + 1] t = t)
    (hψ : WeilConjectures.CurveTrace.EtalePointExtension.descPow β r ≫ (t.val ≫ π) = t.val ≫ π) :
    (WeilConjectures.Etale.sheafFiberPullbackIso π t.val).hom.app B ≫
        (eqToHom (congrArg (fun s : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))) =>
            (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s.val)).obj ((FiniteFields.Etale.smallEtalePullback π).obj B)) ht.symm) ≫
          WeilConjectures.CurveTrace.EtalePointExtension.stalkPowerCat g f β hf ((FiniteFields.Etale.smallEtalePullback π).obj B) ((WeilConjectures.CurveTrace.PullbackCoh.descIso π f.hom hσ).app B)
            (r + 1) t) ≫
        (WeilConjectures.Etale.sheafFiberPullbackIso π t.val).inv.app B =
      WeilConjectures.CurveTrace.EtalePointExtension.galActInv (t.val ≫ π) (WeilConjectures.CurveTrace.EtalePointExtension.descPow β r) hψ B := by
  simp only [Category.assoc]
  rw [← Category.assoc ((WeilConjectures.Etale.sheafFiberPullbackIso π t.val).hom.app B)]
  erw [WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sheafFiberPullbackIso_hom π (congrArg Subtype.val ht.symm) B]
  rw [Category.assoc, ← Category.assoc ((WeilConjectures.Etale.sheafFiberPullbackIso π _).hom.app B),
    WeilConjectures.CurveTrace.EtalePointExtension.stalkPowerCat_desc g f β hf π hσ B r t]
  simp only [WeilConjectures.CurveTrace.EtalePointExtension.galActInv, Category.assoc, Iso.hom_inv_id_app, Category.comp_id, eqToHom_trans_assoc]

end Power

end WeilConjectures.CurveTrace.EtalePointExtension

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

end Generic

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) [IsFinite c] (j : W ⟶ Z) [IsOpenImmersion j]

open WeilConjectures.TraceFormula.Noether (extEmb sigmaPow frobPerm_iterate_fst sigmaPow_extEmb
  extEmb_algebraMap spec_comp_injective pointsToFixed bijective_pointsToFixed fixedField
  finite_fixedField_sigmaPow natCard_fixedField_sigmaPow_le natCard_extension_eq)

section Bijection

variable (r : ℕ) [NeZero r] (e : ℕ) (he : Nat.card κ = p ^ e)

end Bijection

section PointModel

variable {Y Y' : Scheme.{0}}

end PointModel

section LocalTerm

variable (r : ℕ) [NeZero r]

end LocalTerm

open EtalePointExtension

open WeilConjectures.TraceFormula.Noether (sigmaPow_apply)


theorem _root_.WeilConjectures.CurveTrace.Trace.galActInv_eqToHom {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {s₁ s₂ : Spec (.of Ω) ⟶ X} (hs : s₁ = s₂) (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h₁ : φ ≫ s₁ = s₁)
    (h₂ : φ ≫ s₂ = s₂) (T : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj T) hs.symm) ≫
        WeilConjectures.CurveTrace.EtalePointExtension.galActInv s₁ φ h₁ T ≫ eqToHom (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj T) hs) =
      WeilConjectures.CurveTrace.EtalePointExtension.galActInv s₂ φ h₂ T := by
  subst hs
  simp


theorem _root_.WeilConjectures.CurveTrace.Trace.hsTrace_stalkLin_conj {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    {X₁ X₂ : Scheme.{0}} {s₁ : Spec (.of Ω₁) ⟶ X₁} {s₂ : Spec (.of Ω₂) ⟶ X₂}
    {T₁ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₁} {T₂ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₂} (h₁ : n • 𝟙 T₁ = 0)
    (h₂ : n • 𝟙 T₂ = 0)
    (e : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ≅ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂)
    (a : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ⟶ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁)
    (b : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂ ⟶ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂)
    (hab : e.inv ≫ a ≫ e.hom = b)
    [Module.Finite (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₁ T₁ n h₁)] [Module.Projective (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₁ T₁ n h₁)]
    [Module.Finite (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₂ T₂ n h₂)] [Module.Projective (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₂ T₂ n h₂)] :
    WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₁ h₁ a) = WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₂ h₂ b) := by
  rw [← hab, WeilConjectures.CurveTrace.EtalePointExtension.stalkLin_comp n h₂ h₁ h₂, WeilConjectures.CurveTrace.EtalePointExtension.stalkLin_comp n h₁ h₁ h₂, ← WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv_toLinearMap n h₁ h₂ e,
    ← WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv_symm_toLinearMap n h₁ h₂ e]
  exact (WeilConjectures.CurveTrace.hsTrace_conj (WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv n h₁ h₂ e) (WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n h₁ h₁ a)).symm

theorem _root_.solution {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) [IsFinite c]
    (j : W ⟶ Z) [IsOpenImmersion j] (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) (r : ℕ) [NeZero r] (e : ℕ)
    (he : Nat.card κ = p ^ e)
    (t : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure κ)))))
    (ht : (WeilConjectures.CurveTrace.Trace.frobPointPerm p c e he : _ → _)^[r] t = t)
    (u : Spec (.of (AlgebraicClosure κ)) ⟶ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricOpen c j)
    (hu : u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j = t.val)
    (hψ : Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Noether.sigmaPow (k := κ) p e r)) ≫
      (u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) = u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)
    [Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ) (WeilConjectures.Etale.geomToSpec c)
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t)]
    [Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ) (WeilConjectures.Etale.geomToSpec c)
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) t)]
    [Module.Finite (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule (u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed W n F))]
    [Module.Projective (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule (u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed W n F))] :
    WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointFixedStalkPower (WeilConjectures.Etale.geomToSpec c) (asIso (inv (WeilConjectures.Etale.tauSigma p c)))
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) n
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) (WeilConjectures.CurveTrace.Trace.shriekPullBetaIso n p c j F)
        (WeilConjectures.CurveTrace.descendedPointFieldIso (k := κ) p e) (WeilConjectures.CurveTrace.descendedPointFrobenius_base p c e he) r t ht) =
      WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.EtalePointExtension.stalkLin n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed W n F) (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed W n F)
        (WeilConjectures.CurveTrace.EtalePointExtension.galActInv (u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) _ hψ ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F))) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  let G := (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)
  let hG := WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed (WeilConjectures.Etale.geom c) n (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)
  let hF := WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed W n F
  let A := (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F
  let B := (WeilConjectures.Etale.shriek j).obj A
  let πZ := pullback.fst c (WeilConjectures.Etale.toBase κ)
  let β := WeilConjectures.CurveTrace.descendedPointFieldIso (k := κ) p e
  let hf := WeilConjectures.CurveTrace.descendedPointFrobenius_base p c e he
  let σ := asIso (inv (WeilConjectures.Etale.tauSigma p c))
  let hσ : σ.hom ≫ πZ = πZ := WeilConjectures.CurveTrace.inverseTau_comp_projection p c
  let κ' := WeilConjectures.CurveTrace.Trace.shriekPullDescentIso n c j F
  let s := u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j
  have hts : t.val ≫ πZ = s ≫ j := by
    rw [← hu, Category.assoc]
    exact (congrArg (u ≫ ·) (pullback.condition (f := j) (g := πZ))).symm
  let m : (FiniteFields.Etale.smallEtalePullback j).obj B ≅ A :=
    ((WeilConjectures.Etale.restrIsoPullback j).app B).symm ≪≫ (asIso ((WeilConjectures.Etale.shriekAdj j).unit.app A)).symm
  let J := (WeilConjectures.Etale.sheafFiberPullbackIso j s).app B ≪≫ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).mapIso m
  let E : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale t.val)).obj G ≅ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj A :=
    (WeilConjectures.Etale.sf (Scheme.pointSmallEtale t.val)).mapIso κ' ≪≫ ((WeilConjectures.Etale.sheafFiberPullbackIso πZ t.val).app B).symm ≪≫
      eqToIso (congrArg (fun x => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale x)).obj B) hts) ≪≫ J
  haveI : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule t.val G n hG) :=
    (inferInstance : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ) (WeilConjectures.Etale.geomToSpec c) G n hG t))
  haveI : Module.Projective (ZMod n) (WeilConjectures.CurveTrace.EtalePointExtension.stalkModule t.val G n hG) :=
    (inferInstance : Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule (AlgebraicClosure κ) (WeilConjectures.Etale.geomToSpec c) G n hG t))
  have hdesc : WeilConjectures.CurveTrace.EtalePointExtension.descPow β r' = Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Noether.sigmaPow (k := κ) p e (r' + 1))) :=
    WeilConjectures.CurveTrace.Trace.descPow_descended p e r'
  have hψ' : WeilConjectures.CurveTrace.EtalePointExtension.descPow β r' ≫ (t.val ≫ πZ) = t.val ≫ πZ :=
    (WeilConjectures.CurveTrace.EtalePointExtension.perm_iter_val (WeilConjectures.Etale.geomToSpec c) σ β hf πZ hσ r' t).symm.trans (by rw [ht])
  have hψs : WeilConjectures.CurveTrace.EtalePointExtension.descPow β r' ≫ s = s := by rw [hdesc]; exact hψ
  have hP := WeilConjectures.CurveTrace.EtalePointExtension.stalkPowerCat_iso (WeilConjectures.Etale.geomToSpec c) σ β hf (WeilConjectures.CurveTrace.Trace.shriekPullBetaIso n p c j F)
    ((WeilConjectures.CurveTrace.PullbackCoh.descIso πZ σ.hom hσ).app B) κ' (WeilConjectures.CurveTrace.Trace.shriekPullDescentIso_beta n p c j F) (r' + 1) t
  have hD := WeilConjectures.CurveTrace.EtalePointExtension.fixedStalkPower_desc (WeilConjectures.Etale.geomToSpec c) σ β hf πZ hσ B r' t ht hψ'
  have hJ := WeilConjectures.CurveTrace.EtalePointExtension.galActInv_pullbackIso j s (WeilConjectures.CurveTrace.EtalePointExtension.descPow β r') hψs B m
  have hT := WeilConjectures.CurveTrace.Trace.galActInv_eqToHom hts (WeilConjectures.CurveTrace.EtalePointExtension.descPow β r') hψ' (by rw [← Category.assoc, hψs]) B
  rw [WeilConjectures.CurveTrace.EtalePointExtension.finitePointFixedStalkPower_eq]
  refine WeilConjectures.CurveTrace.Trace.hsTrace_stalkLin_conj n hG hF E _ _ ?_
  refine Eq.trans ?_ (WeilConjectures.CurveTrace.EtalePointExtension.galActInv_congr s hdesc hψs hψ A)
  refine Eq.trans ?_ hJ
  rw [← hT, ← hD, hP]
  simp only [E, J, Iso.trans_inv, Iso.trans_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Category.assoc]
  have hsq := (WeilConjectures.CurveTrace.EtalePointExtension.eqToHom_sf_map (s₁ := t.val)
    (s₂ := ((WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) σ β hf : _ → _)^[r' + 1] t).val)
    (congrArg Subtype.val ht).symm κ'.inv).symm
  refine whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ ?_)))
  exact (reassoc_of% hsq) _

end WeilConjectures.CurveTrace.Trace

end

end
