-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.compactTrace_terms
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:34:31.533568+00:00
-- url     : https://prove2.me/submissions/03036971-38c0-4f77-aeda-7d9b45cb2d39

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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_19.hex_0e.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeOriginalComparison
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_6f.hex_e5.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalAcyclic
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_78.hex_ee.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltration
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_23.hex_30.Def_WeilConjectures_CurveTrace_TraceFrobeniusCompactAction
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_27.hex_01.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr2
import Definitions.hex_8c.hex_16.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr5
import Definitions.hex_30.hex_4d.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr5Complement2
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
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
import Theorems.hex_7e.hex_9d.Thm_WeilConjectures_CurveTrace_Trace_chainTrace_single
import Theorems.hex_22.hex_1f.Thm_WeilConjectures_CurveTrace_Trace_exists_shortExact_perfect_models
import Theorems.hex_80.hex_bb.Thm_WeilConjectures_CurveTrace_Trace_nativeFrobenius_acyclic
import Theorems.hex_a6.hex_d9.Thm_WeilConjectures_CurveTrace_Trace_totalFrLam_eq
import Theorems.hex_d0.hex_75.Thm_WeilConjectures_CurveTrace_Trace_totalFr_totalModelIso_eq
import Theorems.hex_8d.hex_5a.Thm_WeilConjectures_CurveTrace_Trace_totalFr_totalStrictMap_hom_eq
import Theorems.hex_ef.hex_85.Thm_WeilConjectures_CurveTrace_Trace_totalModel_hb
import Theorems.hex_28.hex_89.Thm_WeilConjectures_CurveTrace_Trace_totalPullNative_unitCompat
import Theorems.hex_52.hex_0d.Thm_WeilConjectures_CurveTrace_hsTrace_eq_add_of_splitting
import Theorems.hex_f0.hex_de.Thm_WeilConjectures_TraceFormula_Additivity_perfectTrace_unique
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditiveFormalism

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded {C : CochainComplex (ModuleCat R) ℤ} (hC : WeilConjectures.CurveTrace.IsBounded C)
    {M : Type*} [AddCommMonoid M] (f : ℤ → M) (hf : ∀ n, Subsingleton (C.X n) → f n = 0) :
    f.HasFiniteSupport := by
  obtain ⟨S, hS⟩ := hC
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra h
  exact hn (hf n (hS n h))

variable {C D : CochainComplex (ModuleCat R) ℤ}

lemma _root_.WeilConjectures.CurveTrace.hsTrace_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : WeilConjectures.CurveTrace.hsTrace f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, WeilConjectures.CurveTrace.hsTrace_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_degTrace (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    (fun n ↦ (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n).HasFiniteSupport :=
  WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded hC _ fun n h ↦ by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n), smul_zero]

variable [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]

section Additivity

variable (S : ShortComplex (HomologicalComplex (ModuleCat R) (ComplexShape.up ℤ)))
  [∀ n, Module.Finite R (S.X₁.X n)] [∀ n, Module.Projective R (S.X₁.X n)]
  [∀ n, Module.Finite R (S.X₂.X n)] [∀ n, Module.Projective R (S.X₂.X n)]
  [∀ n, Module.Finite R (S.X₃.X n)] [∀ n, Module.Projective R (S.X₃.X n)]


lemma _root_.WeilConjectures.CurveTrace.degTrace_of_splitting (Φ : S ⟶ S) (n : ℤ)
    (σ : (S.map (eval _ _ n)).Splitting) :
    WeilConjectures.CurveTrace.degTrace Φ.τ₂ n = WeilConjectures.CurveTrace.degTrace Φ.τ₁ n + WeilConjectures.CurveTrace.degTrace Φ.τ₃ n := by
  have hri := congrArg ModuleCat.Hom.hom σ.f_r
  have hps := congrArg ModuleCat.Hom.hom σ.s_g
  have hid := congrArg ModuleCat.Hom.hom σ.id
  have hi := congrArg (fun f : S.X₁ ⟶ S.X₂ ↦ (f.f n).hom) Φ.comm₁₂
  have hp := congrArg (fun f : S.X₂ ⟶ S.X₃ ↦ (f.f n).hom) Φ.comm₂₃
  simp only [comp_f, ModuleCat.hom_comp] at hi hp
  rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hri hps
  rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_id] at hid
  exact WeilConjectures.CurveTrace.hsTrace_eq_add_of_splitting (S.f.f n).hom (S.g.f n).hom σ.r.hom σ.s.hom hri hps hid
    hi.symm hp


theorem _root_.WeilConjectures.CurveTrace.altTrace_of_splitting (Φ : S ⟶ S)
    (σ : ∀ n, Nonempty (S.map (eval _ _ n)).Splitting)
    (h₁ : WeilConjectures.CurveTrace.IsBounded S.X₁) (h₃ : WeilConjectures.CurveTrace.IsBounded S.X₃) :
    WeilConjectures.CurveTrace.altTrace Φ.τ₂ = WeilConjectures.CurveTrace.altTrace Φ.τ₁ + WeilConjectures.CurveTrace.altTrace Φ.τ₃ := by
  rw [WeilConjectures.CurveTrace.altTrace, WeilConjectures.CurveTrace.altTrace, WeilConjectures.CurveTrace.altTrace,
    ← finsum_add_distrib (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace h₁ _) (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace h₃ _)]
  exact finsum_congr fun n ↦ by rw [WeilConjectures.CurveTrace.degTrace_of_splitting S Φ n (σ n).some, smul_add]


theorem _root_.WeilConjectures.CurveTrace.altTrace_of_shortExact (hS : S.ShortExact) (Φ : S ⟶ S)
    (h₁ : WeilConjectures.CurveTrace.IsBounded S.X₁) (h₃ : WeilConjectures.CurveTrace.IsBounded S.X₃) :
    WeilConjectures.CurveTrace.altTrace Φ.τ₂ = WeilConjectures.CurveTrace.altTrace Φ.τ₁ + WeilConjectures.CurveTrace.altTrace Φ.τ₃ := by
  apply WeilConjectures.CurveTrace.altTrace_of_splitting S Φ _ h₁ h₃
  intro n
  have : Projective (S.map (eval (ModuleCat R) (ComplexShape.up ℤ) n)).X₃ := by
    change Projective (S.X₃.X n)
    infer_instance
  exact ⟨((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).splittingOfProjective⟩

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


theorem _root_.WeilConjectures.CurveTrace.Trace.functor_map_endPow {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {Z : C}
    (f : End Z) (r : ℕ) : F.map (WeilConjectures.CurveTrace.Trace.endPow f r) = WeilConjectures.CurveTrace.Trace.endPow (F.map f) r := by
  unfold WeilConjectures.CurveTrace.Trace.endPow
  induction r with
  | zero => simp only [pow_zero, End.one_def, CategoryTheory.Functor.map_id]
  | succ r ih => rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Functor.map_comp, ih]

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end OnComplexGeneric

section TotalPull

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

end TotalPull

section FrobTotal

open CategoryTheory.Abelian


theorem _root_.WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n (inv (WeilConjectures.Etale.tauSigma p c))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).obj
            ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j))).obj
              (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom c) n).map (WeilConjectures.CurveTrace.Trace.totalFrobBeta n p c j P m) := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius, WeilConjectures.CurveTrace.CompactFrobenius.compactActionFromCoefficient,
    WeilConjectures.CurveTrace.CompactFrobenius.nativeCompactSectionsPullbackIso, WeilConjectures.CurveTrace.Trace.totalFrobBeta, WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.map_comp, Functor.comp_map, Iso.app_hom, Iso.symm_hom]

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

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

section TotalFrPlus

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]


theorem _root_.WeilConjectures.CurveTrace.Trace.totalFrLam_eq_plus' (K : WeilConjectures.CurveTrace.CoefficientComplex.Category Y n) (a : ℤ) [K.obj.IsStrictlyGE a]
    (β : ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj ⟶ K.obj) :
    WeilConjectures.CurveTrace.Trace.totalFrLam n σ K β = (WeilConjectures.CurveTrace.Trace.totalFrSecPlusIso n K a).inv ≫
      WeilConjectures.CurveTrace.Trace.totalFrStrictHom n σ K a β ≫ (WeilConjectures.CurveTrace.Trace.totalFrSecPlusIso n K a).hom :=
  WeilConjectures.CurveTrace.Trace.totalFrLam_eq n σ K a β

end TotalFrPlus

section TotalFrModel


theorem _root_.WeilConjectures.CurveTrace.Trace.totalFrNatGen_app_eq {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {Y : Scheme.{0}}
    (σ : Y ⟶ Y) [IsIso σ] (A : 𝒳 ⥤ 𝒴) (B : 𝒴 ⥤ WeilConjectures.CurveTrace.CoefficientComplex.Category Y n)
    (β : ∀ P, ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (B.obj (A.obj P)).obj ⟶ (B.obj (A.obj P)).obj)
    (hβ : ∀ {P P'} (g : P ⟶ P'), ((FiniteFields.Etale.smallEtalePullback σ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (B.map (A.map g)).hom ≫ β P' = β P ≫ (B.map (A.map g)).hom)
    (P : 𝒳) (a : ℤ) [(B.obj (A.obj P)).obj.IsStrictlyGE a] :
    (WeilConjectures.CurveTrace.Trace.totalFrNatGen n σ A B β hβ).app P =
      (WeilConjectures.CurveTrace.Trace.totalFrSecPlusIsoGen n A B P a).inv ≫
        WeilConjectures.CurveTrace.Trace.totalFrStrictHom n σ (B.obj (A.obj P)) a (β P) ≫
        (WeilConjectures.CurveTrace.Trace.totalFrSecPlusIsoGen n A B P a).hom :=
  WeilConjectures.CurveTrace.Trace.totalFrLam_eq_plus' n σ (B.obj (A.obj P)) a (β P)

end TotalFrModel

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

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso_hom_eq (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).hom =
      DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m)).hom ≫
          DerivedCategory.Plus.Qh.map (WeilConjectures.CurveTrace.functorHomotopyPlusIso
            (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n) (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)).hom) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)).obj ≫
        DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom :=
  rfl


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

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.totalFrob_acyclic (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    (θ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m) ⟶ WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)
    (hθ : WeilConjectures.CurveTrace.Trace.TotalPullUnitCompat n p c j P m θ) :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) ≫
        (WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m)).hom =
      (WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m)).hom ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map
          (WeilConjectures.CurveTrace.Trace.totalStrictMap n p c j P m θ)) := by
  rw [WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq n p c j P m]
  exact WeilConjectures.CurveTrace.Trace.nativeFrobenius_acyclic n (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m) θ
    (WeilConjectures.CurveTrace.Trace.totalFrobBeta n p c j P m) (WeilConjectures.CurveTrace.Trace.totalModel_hb n p c j P m θ hθ)

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactSections_total_at (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    (θ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m) ⟶ WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)
    (hθ : WeilConjectures.CurveTrace.Trace.TotalPullUnitCompat n p c j P m θ)
    (F : (WeilConjectures.CurveTrace.Trace.totalModel n c j).obj P ⟶ (WeilConjectures.CurveTrace.Trace.totalModel n c j).obj P)
    (hF : F = (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).inv ≫
          (WeilConjectures.CurveTrace.Trace.totalStrictMap n p c j P m θ).hom ≫
          (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom) :
    (DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m)).hom ≫
          DerivedCategory.Plus.Qh.map (WeilConjectures.CurveTrace.functorHomotopyPlusIso
            (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n) (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)).hom) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)).obj ≫
        DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom) ≫
      DerivedCategory.Q.map F =
    DerivedCategory.Plus.ι.map
        (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) ≫
      DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m)).hom ≫
          DerivedCategory.Plus.Qh.map (WeilConjectures.CurveTrace.functorHomotopyPlusIso
            (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n) (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)).hom) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom c) n).mapCochainComplexPlus.obj (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)).obj ≫
        DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom := by
  rw [hF]
  simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc,
    WeilConjectures.CurveTrace.functorHomotopyPlusIso_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← WeilConjectures.CurveTrace.Trace.plusQh_quotientCompQhIso_assoc,
    ← Functor.map_comp_assoc DerivedCategory.Plus.ι (WeilConjectures.CurveTrace.Trace.acyclicVia n (WeilConjectures.CurveTrace.Trace.totalResolutionIso n c j P m)).hom,
    ← WeilConjectures.CurveTrace.Trace.totalFrob_acyclic n p c j P m θ hθ, Functor.map_comp_assoc]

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

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

section FrobTotal

open CategoryTheory.Abelian

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.totalFr_exists :
    ∃ Fr : WeilConjectures.CurveTrace.Trace.totalModel n c j ⟶ WeilConjectures.CurveTrace.Trace.totalModel n c j,
      ∀ (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m],
        Fr.app P = (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).inv ≫
          (WeilConjectures.CurveTrace.Trace.totalStrictMap n p c j P m (WeilConjectures.CurveTrace.Trace.totalPullNative n p c j P m)).hom ≫
          (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom := by
  refine ⟨WeilConjectures.CurveTrace.Trace.totalFrNat n p c j, fun P m _ ↦ ?_⟩
  rw [WeilConjectures.CurveTrace.Trace.totalFr_totalModelIso_eq, WeilConjectures.CurveTrace.Trace.totalFr_totalStrictMap_hom_eq]
  exact WeilConjectures.CurveTrace.Trace.totalFrNatGen_app_eq n (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.Trace.shriekPullComplex n c j)
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.toStrictComplex (WeilConjectures.Etale.geom c) n) (WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll n p c j)
    (fun g ↦ WeilConjectures.CurveTrace.Trace.shriekPullBetaAbAll_naturality n p c j g) P m

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.totalPull_exists :
    ∃ (θ : ∀ (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m],
        (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.obj
          (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m) ⟶ WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)
      (Fr : WeilConjectures.CurveTrace.Trace.totalModel n c j ⟶ WeilConjectures.CurveTrace.Trace.totalModel n c j),
      (∀ (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m],
        WeilConjectures.CurveTrace.Trace.TotalPullUnitCompat n p c j P m (θ P m)) ∧
      ∀ (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m],
        Fr.app P = (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).inv ≫
          (WeilConjectures.CurveTrace.Trace.totalStrictMap n p c j P m (θ P m)).hom ≫
          (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom := by
  obtain ⟨Fr, hFr⟩ := WeilConjectures.CurveTrace.Trace.totalFr_exists n p c j
  exact ⟨fun P m _ ↦ WeilConjectures.CurveTrace.Trace.totalPullNative n p c j P m, Fr,
    fun P m _ ↦ WeilConjectures.CurveTrace.Trace.totalPullNative_unitCompat n p c j P m, hFr⟩

end FrobTotal

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactSections_total_of (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    (θ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (inv (WeilConjectures.Etale.tauSigma p c))).mapCochainComplexPlus.obj
      (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m) ⟶ WeilConjectures.CurveTrace.Trace.totalResolutionPlus n c j P m)
    (hθ : WeilConjectures.CurveTrace.Trace.TotalPullUnitCompat n p c j P m θ)
    (F : (WeilConjectures.CurveTrace.Trace.totalModel n c j).obj P ⟶ (WeilConjectures.CurveTrace.Trace.totalModel n c j).obj P)
    (hF : F = (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).inv ≫
          (WeilConjectures.CurveTrace.Trace.totalStrictMap n p c j P m θ).hom ≫
          (WeilConjectures.CurveTrace.Trace.totalModelIso n c j P m).hom) :
    DerivedCategory.Q.map F ≫ (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv =
      (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv ≫
        DerivedCategory.Plus.ι.map
          (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso_hom_eq]
  exact WeilConjectures.CurveTrace.Trace.compactSections_total_at n p c j P m θ hθ F hF

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactSections_total :
    ∃ Fr : WeilConjectures.CurveTrace.Trace.totalModel n c j ⟶ WeilConjectures.CurveTrace.Trace.totalModel n c j, ∀ (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
      [P.IsStrictlyGE m],
      DerivedCategory.Q.map (Fr.app P) ≫ (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv =
        (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv ≫
          DerivedCategory.Plus.ι.map
            (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) := by
  obtain ⟨θ, Fr, hθ, hFr⟩ := WeilConjectures.CurveTrace.Trace.totalPull_exists n p c j
  exact ⟨Fr, fun P m _ ↦ WeilConjectures.CurveTrace.Trace.compactSections_total_of n p c j P m (θ P m) (hθ P m) (Fr.app P) (hFr P m)⟩


theorem _root_.WeilConjectures.CurveTrace.Trace.compactSections_total_pow :
    ∃ Fr : WeilConjectures.CurveTrace.Trace.totalModel n c j ⟶ WeilConjectures.CurveTrace.Trace.totalModel n c j, ∀ (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
      [P.IsStrictlyGE m] (r : ℕ),
      DerivedCategory.Q.map (WeilConjectures.CurveTrace.Trace.endPow (Fr.app P) r) ≫ (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv =
        (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv ≫
          WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) r := by
  obtain ⟨Fr, hFr⟩ := WeilConjectures.CurveTrace.Trace.compactSections_total n p c j
  refine ⟨Fr, fun P m _ r ↦ ?_⟩
  rw [WeilConjectures.CurveTrace.Trace.functor_map_endPow]
  exact (WeilConjectures.CurveTrace.Trace.end_pow_comm _ _ _ (hFr P m) r).trans
    (congrArg (fun g ↦ (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j P m).inv ≫ g)
      (WeilConjectures.CurveTrace.Trace.functor_map_endPow DerivedCategory.Plus.ι _ r).symm)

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


theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_of_shortExact (S : ShortComplex (CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ))
    (hS : S.ShortExact) (m : ℤ) [i₁ : S.X₁.IsStrictlyGE m] [i₂ : S.X₂.IsStrictlyGE m]
    [i₃ : S.X₃.IsStrictlyGE m] (r : ℕ) {t₁ t₃ : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h₁ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₁ m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₁ m) r) t₁)
    (h₃ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₃ m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₃ m) r) t₃) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₂ m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₂ m) r) (t₁ + t₃) := by
  obtain ⟨T, hT, Φ, f₁, p₁, f₂, p₂, f₃, p₃, b₁, b₂, b₃, e₁, e₂, e₃, he₁, he₂, he₃⟩ :=
    WeilConjectures.CurveTrace.Trace.exists_shortExact_perfect_models n p c j S hS m r ⟨t₁, h₁⟩ ⟨t₃, h₃⟩
  have ht₁ : WeilConjectures.CurveTrace.altTrace Φ.τ₁ = t₁ :=
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique ⟨T.X₁, f₁, p₁, b₁, e₁, Φ.τ₁, he₁, rfl⟩ h₁
  have ht₃ : WeilConjectures.CurveTrace.altTrace Φ.τ₃ = t₃ :=
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique ⟨T.X₃, f₃, p₃, b₃, e₃, Φ.τ₃, he₃, rfl⟩ h₃
  refine ⟨T.X₂, f₂, p₂, b₂, e₂, Φ.τ₂, he₂, ?_⟩
  rw [← ht₁, ← ht₃]
  exact WeilConjectures.CurveTrace.altTrace_of_shortExact T hT Φ b₁ b₃


theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_zero (L : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [L.IsStrictlyGE m] (hL : IsZero L) (r : ℕ) {τ : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n L m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n L m) r) τ) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n L m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n L m) r) 0 := by
  let S : ShortComplex (CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) := ShortComplex.mk (𝟙 L) (0 : L ⟶ L) (by simp)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hL
      mono_f := inferInstanceAs (Mono (𝟙 L))
      epi_g := hL.epi (0 : L ⟶ L) }
  have h2 := WeilConjectures.CurveTrace.Trace.compactTrace_of_shortExact n p c j S hS m r (i₁ := ‹L.IsStrictlyGE m›)
    (i₂ := ‹L.IsStrictlyGE m›) (i₃ := ‹L.IsStrictlyGE m›) h h
  have he : τ = τ + τ := h.unique h2
  have h0 : τ = 0 := by simpa using he
  rwa [h0] at h

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_single (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) (m : ℤ) (r : ℕ) {t : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.singlePlus n F))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n F) r) t) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace
      (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) m).obj F) m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) m).obj F) m) r)
      ((m.negOnePow : ℤ) • t) := by
  obtain ⟨Fr, hFr⟩ := WeilConjectures.CurveTrace.Trace.compactSections_total_pow n p c j
  have gen : ∀ {A B : DerivedCategory (ModuleCat.{1} (ZMod n))} (E : A ≅ B) (φ : A ⟶ A)
      (ψ : B ⟶ B), ψ ≫ E.inv = E.inv ≫ φ → φ ≫ E.hom = E.hom ≫ ψ := fun E φ ψ h ↦ by
    rw [← cancel_epi E.inv, ← reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  have h0 := WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso n p c j (WeilConjectures.CurveTrace.Trace.singlePlusIsoPlusOf n F) r h
  have base : WeilConjectures.CurveTrace.Trace.ChainTrace n c j Fr r ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) 0).obj F) t :=
    h0.of_iso _ (gen _ _ _ (hFr _ 0 r))
  exact (WeilConjectures.CurveTrace.Trace.chainTrace_single n c j Fr r F base m).of_iso
    (WeilConjectures.CurveTrace.Trace.compactSectionsTotalIso n c j _ m).symm (hFr _ m r)

end Triangle

section OpenClosed

variable {X U U' Z Zb : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j'] (iZ : Z ⟶ U) [IsClosedImmersion iZ]
  (cZ : Zb ⟶ Spec (.of κ)) (jZ : Z ⟶ Zb) [IsOpenImmersion jZ]

section Points

variable (r : ℕ) [NeZero r]

end Points

end OpenClosed

section Terms

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]
  (K : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]

theorem _root_.solution [IsProper c] (r : ℕ) (t : ℤ → WeilConjectures.CurveTrace.TraceQuot (R := ZMod n))
    (ht : ∀ i, WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.singlePlus n (K.X i)))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n (K.X i)) r) (t i)) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n K a)) (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n K a) r)
      (∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • t i) := by
  have zeroCase : ∀ (a' : ℤ) (L : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) [L.IsStrictlyGE a']
      [L.IsStrictlyLE b], b < a' →
      (∀ i, a' ≤ i → WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.singlePlus n (L.X i)))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n (L.X i)) r) (t i)) →
      WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n L a'))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n L a') r)
        (∑ i ∈ Finset.Icc a' b, (i.negOnePow : ℤ) • t i) := by
    intro a' L _ _ hab hL
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hX : ∀ i, IsZero (L.X i) := fun i ↦ by
      by_cases hi : i < a'
      · exact L.isZero_of_isStrictlyGE a' i hi
      · exact L.isZero_of_isStrictlyLE b i (by omega)
    have hZ : IsZero L := (IsZero.iff_id_eq_zero _).2
      (HomologicalComplex.hom_ext _ _ fun i ↦ (hX i).eq_of_src _ _)
    have hA : IsZero ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) a').obj (L.X a')) :=
      (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun i ↦ by
        by_cases hi : i = a'
        · exact ((hX a').of_iso (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) a'
            (L.X a') i hi)).eq_of_src _ _
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a' (L.X a') i
            hi).eq_of_src _ _)
    let E : (⟨(CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) a').obj (L.X a'), a', inferInstance⟩ :
        CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) ≅ ⟨L, a', inferInstance⟩ :=
      (CochainComplex.Plus.fullyFaithfulι _).preimageIso (hA.iso hZ)
    exact WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_zero n p c j L a' hZ r
      (WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso n p c j (DerivedCategory.Plus.Q.mapIso E) r
        (WeilConjectures.CurveTrace.Trace.compactTrace_single n p c j (L.X a') a' r (hL a' le_rfl)))
  have key : ∀ (k : ℕ) (a' : ℤ) (L : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) [L.IsStrictlyGE a']
      [L.IsStrictlyLE b], b + 1 - a' ≤ k →
      (∀ i, a' ≤ i → WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.singlePlus n (L.X i)))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.singlePlus n (L.X i)) r) (t i)) →
      WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n L a'))
        (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n L a') r)
        (∑ i ∈ Finset.Icc a' b, (i.negOnePow : ℤ) • t i) := by
    intro k
    induction k with
    | zero =>
      intro a' L _ _ hk hL
      exact zeroCase a' L (by omega) hL
    | succ k ih =>
      intro a' L _ _ hk hL
      by_cases hab : b < a'
      · exact zeroCase a' L hab hL
      have hN : (WeilConjectures.CurveTrace.CoefficientFiltration.next L a').IsStrictlyGE a' :=
        CochainComplex.isStrictlyGE_of_ge _ a' (a' + 1) (by omega)
      have hNb : (WeilConjectures.CurveTrace.CoefficientFiltration.next L a').IsStrictlyLE b := by
        rw [CochainComplex.isStrictlyLE_iff]
        intro i hi
        have := WeilConjectures.CurveTrace.CoefficientFiltration.next_inclusion_isIso L a' i (by omega)
        exact (L.isZero_of_isStrictlyLE b i hi).of_iso
          (asIso ((kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection L a')).f i))
      have h₁ := ih (a' + 1) (WeilConjectures.CurveTrace.CoefficientFiltration.next L a') (by omega) (fun i hi ↦ by
        have := WeilConjectures.CurveTrace.CoefficientFiltration.next_inclusion_isIso L a' i (by omega)
        exact WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso n p c j
          (((DerivedCategory.Plus.singleFunctors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)).functor 0).mapIso
            (asIso ((kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection L a')).f i)).symm) r
          (hL i (by omega)))
      have h₃ := WeilConjectures.CurveTrace.Trace.compactTrace_single n p c j (L.X a') a' r (hL a' le_rfl)
      have h₂ := WeilConjectures.CurveTrace.Trace.compactTrace_of_shortExact n p c j (WeilConjectures.CurveTrace.CoefficientFiltration.shortComplex L a')
        (WeilConjectures.CurveTrace.CoefficientFiltration.shortExact L a') a' r (i₁ := hN) (i₂ := ‹L.IsStrictlyGE a'›)
        (i₃ := (inferInstance :
          ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) a').obj (L.X a')).IsStrictlyGE a'))
        h₁ h₃
      have hs : ∑ i ∈ Finset.Icc a' b, (i.negOnePow : ℤ) • t i =
          (∑ i ∈ Finset.Icc (a' + 1) b, (i.negOnePow : ℤ) • t i) + (a'.negOnePow : ℤ) • t a' := by
        have : Finset.Icc a' b = insert a' (Finset.Icc (a' + 1) b) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [this, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      rw [hs]
      exact h₂
  exact key (b + 1 - a).toNat a K (by omega) (fun i _ ↦ ht i)

end Terms

section Sheaves

end Sheaves

end WeilConjectures.CurveTrace.Trace

end

end
