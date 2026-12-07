-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.deckFinite_block_fiber_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:12:19.491685+00:00
-- url     : https://prove2.me/submissions/88a6edcc-7dc0-4e54-9a5b-9b2aec5f6c4c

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
import Mathlib.RingTheory.Etale.Field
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_8a.hex_c3.Def_WeilConjectures_CurveTrace_TraceCurveComponentPullback
import Definitions.hex_f7.hex_76.Def_WeilConjectures_CurveTrace_TwistRootFrameCoefficientDeck
import Definitions.hex_61.hex_32.Def_WeilConjectures_CurveTrace_TwistRootFrameDeckFibres
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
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
import Theorems.hex_29.hex_1f.Thm_WeilConjectures_CurveTrace_Twist_bcDeck_stalk_zero
import Theorems.hex_f2.hex_a2.Thm_WeilConjectures_CurveTrace_Twist_bcInv_stalk_zero
import Theorems.hex_82.hex_d4.Thm_WeilConjectures_CurveTrace_Twist_componentPushforward_fiber_isZero
import Theorems.hex_91.hex_cc.Thm_WeilConjectures_CurveTrace_Twist_regularDeck_stalk_local
import Theorems.hex_47.hex_46.Thm_WeilConjectures_Etale_stalkHom_injective
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Twist.deckFibresFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.deckFibresNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameDeckFinite

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace





namespace WeilConjectures.CurveTrace.Trace.Curve

set_option autoImplicit false

set_option maxHeartbeats 400000

set_option Elab.async false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {U X V Y : Scheme.{0}}
  (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ X)
  (p : V ⟶ U) (j' : V ⟶ Y) [IsOpenImmersion j']
  (H : IsPullback p j' j f)

section GenuineComponents

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct

variable (Y : Scheme.{0}) [IsNoetherian Y] (a : Aut Y)


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.indexedComponentSchemeIso_inclusion (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index Y) :
    (WeilConjectures.CurveTrace.Trace.Curve.indexedComponentSchemeIso Y a i).hom ≫ WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion Y (WeilConjectures.CurveTrace.Trace.Curve.indexedComponentPermutation Y a i) =
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion Y i ≫ a.hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end GenuineComponents

end WeilConjectures.CurveTrace.Trace.Curve

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (Index inclusion componentSheaf sheafDecomposition piece)

open WeilConjectures.CurveTrace.Trace.Curve (indexedComponentPermutation indexedComponentSchemeIso indexedComponentSchemeIso_inclusion)

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

section General

variable {Y O : Scheme.{0}} (f : Y ⟶ O) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ O)


theorem _root_.WeilConjectures.CurveTrace.Twist.stalkMap_push_naturality {G G' : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} (φ : G ⟶ G') (t : WeilConjectures.Etale.FibPt f s) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((FiniteFields.Etale.smallEtalePushforward f).map φ) ≫
        WeilConjectures.Etale.stalkMap f s G' t =
      WeilConjectures.Etale.stalkMap f s G t ≫ (Scheme.pointSmallEtale t.1).sheafFiber.map φ := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun V x ↦ ?_)
  change (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫
      (Scheme.pointSmallEtale _).presheafFiber.map ((FiniteFields.Etale.smallEtalePushforward _).map φ).hom ≫ _ =
    (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫ _ ≫
      (Scheme.pointSmallEtale t.1).presheafFiber.map φ.hom
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, WeilConjectures.Etale.toPresheafFiber_stalkMap,
    WeilConjectures.Etale.toPresheafFiber_stalkMap_assoc, GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

theorem _root_.WeilConjectures.CurveTrace.Twist.stalkMap_push_naturality_apply {G G' : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} (φ : G ⟶ G')
    (t : WeilConjectures.Etale.FibPt f s) (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((FiniteFields.Etale.smallEtalePushforward f).obj G))) :
    WeilConjectures.Etale.stalkMap f s G' t ((Scheme.pointSmallEtale s).sheafFiber.map ((FiniteFields.Etale.smallEtalePushforward f).map φ) z) =
      (Scheme.pointSmallEtale t.1).sheafFiber.map φ (WeilConjectures.Etale.stalkMap f s G t z) := by
  have h := ConcreteCategory.congr_hom (WeilConjectures.CurveTrace.Twist.stalkMap_push_naturality f s φ t) z
  simpa only [ConcreteCategory.comp_apply] using h

end General

section Projector

variable (Y : Scheme.{0}) [IsNoetherian Y]

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]


theorem _root_.WeilConjectures.CurveTrace.Twist.componentProjector_fiber_eq_zero (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (i : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index Y)
    (t : Spec (.of Ω) ⟶ Y) (ht : t default ∉ Set.range (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion Y i)) :
    (Scheme.pointSmallEtale t).sheafFiber.map (WeilConjectures.CurveTrace.Twist.componentProjector Y F i) = 0 := by
  rw [WeilConjectures.CurveTrace.Twist.componentProjector, CategoryTheory.Functor.map_comp,
    (WeilConjectures.CurveTrace.Twist.componentPushforward_fiber_isZero Y i t ht _).eq_of_tgt
      ((Scheme.pointSmallEtale t).sheafFiber.map ((WeilConjectures.Etale.restrAdj (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion Y i)).unit.app F)) 0,
    zero_comp]

end Projector

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (n : ℕ)

local instance _root_.WeilConjectures.CurveTrace.Twist.deckFibresProjectionFinite : IsFinite (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) := by
  have : IsFinite R.P.hom := R.finite_projection
  infer_instance

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameOpen c U)


theorem _root_.WeilConjectures.CurveTrace.Twist.deckFinite_stalk_local (g : WeilConjectures.CurveTrace.FrameCover.Group M) (t : WeilConjectures.Etale.FibPt (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) s)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).obj
      (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)))))
    (hz : WeilConjectures.Etale.stalkMap (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) s _ (WeilConjectures.CurveTrace.Twist.deckPt c U R s g t) z = 0) :
    WeilConjectures.Etale.stalkMap (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) s _ t
      ((Scheme.pointSmallEtale s).sheafFiber.map (WeilConjectures.CurveTrace.Twist.frameDeckFiniteCoefficient c U R n g) z) = 0 := by
  simp only [WeilConjectures.CurveTrace.Twist.frameDeckFiniteCoefficient, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  erw [WeilConjectures.CurveTrace.Twist.stalkMap_push_naturality_apply]
  erw [WeilConjectures.CurveTrace.Twist.bcDeck_stalk_zero c U R n s g t _
    (WeilConjectures.CurveTrace.Twist.regularDeck_stalk_local c U R n s g t _ (WeilConjectures.CurveTrace.Twist.bcInv_stalk_zero c U R n s g t z hz)), map_zero]

variable [IsProper c]


theorem _root_.WeilConjectures.CurveTrace.Twist.deckPt_not_mem (g : WeilConjectures.CurveTrace.FrameCover.Group M) (t : WeilConjectures.Etale.FibPt (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) s)
    (i l : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R))
    (h : WeilConjectures.CurveTrace.Trace.Curve.indexedComponentPermutation (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd) l ≠ i)
    (ht : t.1 default ∈ Set.range (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) l)) :
    (WeilConjectures.CurveTrace.Twist.deckPt c U R s g t).1 default ∉ Set.range (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) i) := by
  obtain ⟨x, hx⟩ := ht
  have hm : (WeilConjectures.CurveTrace.Twist.deckPt c U R s g t).1 default ∈
      Set.range (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)
        (WeilConjectures.CurveTrace.Trace.Curve.indexedComponentPermutation (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd) l)) := by
    refine ⟨(WeilConjectures.CurveTrace.Trace.Curve.indexedComponentSchemeIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd) l).hom x, ?_⟩
    change ((WeilConjectures.CurveTrace.Trace.Curve.indexedComponentSchemeIso (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd) l).hom ≫
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) _) x = (t.1 ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd).hom) default
    rw [WeilConjectures.CurveTrace.Trace.Curve.indexedComponentSchemeIso_inclusion, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx]
  exact Set.disjoint_left.mp (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.disjoint (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) _ i h) hm

theorem _root_.solution (g : WeilConjectures.CurveTrace.FrameCover.Group M) (i l : WeilConjectures.CurveTrace.ParallelComponents.Coproduct.Index (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R))
    (h : WeilConjectures.CurveTrace.Trace.Curve.indexedComponentPermutation (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd) l ≠ i) :
    (Scheme.pointSmallEtale s).sheafFiber.map
      ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).map
          (WeilConjectures.CurveTrace.Twist.componentProjector (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) i) ≫
        WeilConjectures.CurveTrace.Twist.frameDeckFiniteCoefficient c U R n g ≫
        (FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R)).map
          (WeilConjectures.CurveTrace.Twist.componentProjector (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) l)) =
      0 := by
  ext w
  apply WeilConjectures.Etale.stalkHom_injective (f := WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameProjection c U R) (s := s)
    (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))
  funext t
  simp only [AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply, map_zero, Pi.zero_apply]
  change WeilConjectures.Etale.stalkMap _ s _ t _ = 0
  simp only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  rw [WeilConjectures.CurveTrace.Twist.stalkMap_push_naturality_apply]
  by_cases ht : t.1 default ∈ Set.range (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.inclusion (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) l)
  · rw [WeilConjectures.CurveTrace.Twist.deckFinite_stalk_local c U R n s g t _ (by
      rw [WeilConjectures.CurveTrace.Twist.stalkMap_push_naturality_apply, WeilConjectures.CurveTrace.Twist.componentProjector_fiber_eq_zero _ _ _ _
        (WeilConjectures.CurveTrace.Twist.deckPt_not_mem c U R s g t i l h ht)]
      rfl), map_zero]
  · rw [WeilConjectures.CurveTrace.Twist.componentProjector_fiber_eq_zero _ _ _ _ ht]
    rfl

end WeilConjectures.CurveTrace.Twist

end

end
