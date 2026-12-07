-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_injection_eq_cmp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:11:38.223498+00:00
-- url     : https://prove2.me/submissions/7df58cb5-4dbc-4591-9e5f-73c892c45897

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
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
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
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_4c.hex_df.Def_WeilConjectures_Etale_CohPullbackHeavy
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_97.hex_e3.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreLimitIso
import Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_66.hex_6a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseProLimSetup
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_f8.hex_3a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullLimit
import Definitions.hex_2e.hex_42.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullOver
import Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
import Definitions.hex_c3.hex_03.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteMapProjected
import Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
import Definitions.hex_16.hex_55.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageObjectIso
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
import Definitions.hex_4e.hex_f4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalSetup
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
import Theorems.hex_6b.hex_1c.Thm_WeilConjectures_TraceFormula_Glue_finishBase_rawLanMate_on_injection_abstract
import Theorems.hex_01.hex_d8.Thm_WeilConjectures_TraceFormula_Glue_finishBase_site_projStage
import Theorems.hex_6c.hex_5d.Thm_WeilConjectures_TraceFormula_Glue_finishBase_site_projV
set_option autoImplicit false

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y] (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  [CompactSpace V.left] [QuasiSeparatedSpace V.left]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_on_injection (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X)
    (l : Over i)
    (x : Ext (WeilConjectures.Etale.freeSheaf (Scheme.smallEtaleTopology X)
      ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l))) G q) :
    (WeilConjectures.TraceFormula.Glue.rawLan_relHMate (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))) q G).app
        (op (WeilConjectures.Etale.ProLim.limObj (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) i V))
      ((WeilConjectures.Etale.ProLim.lanObjIso (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_isLimit c) (pullback.fst c (WeilConjectures.Etale.toBase k))
        (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) i V (WeilConjectures.Etale.relHPre g q G)).inv
          (colimit.ι (WeilConjectures.Etale.ProLim.stageF (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c)
            (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c)
            i V (WeilConjectures.Etale.relHPre g q G)) (op l) x)) =
    (WeilConjectures.Etale.relHPre (pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k))) q
      ((FiniteFields.Etale.smallEtalePullback (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))).obj G)).map
      (WeilConjectures.Etale.ProLim.canon (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) (pullback.fst c (WeilConjectures.Etale.toBase k))
        (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) i V l).op
      (WeilConjectures.Etale.relHBaseChange (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k)))
        q G (WeilConjectures.Etale.ProLim.stageObj i V l) x) :=
  WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_on_injection_abstract
    (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_isLimit c) (pullback.fst c (WeilConjectures.Etale.toBase k))
    (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) g (pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)))
    (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))
    (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))) i V q G l x

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

open WeilConjectures.Etale.CohPb

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_cmp_eq_pbExt
    {X : Scheme.{0}} {I : Type} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ X.Etale} {C : Cone (WeilConjectures.Etale.ProLim.Ed E)} (P : C.pt ⟶ X)
    (hP : ∀ j, C.π.app j ≫ (E.obj j).hom = P)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (i : I) (V : (E.obj i).left.Etale) (q : ℕ)
    (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (l : Over i)
    (x : Ext (WeilConjectures.Etale.freeSheaf (Scheme.smallEtaleTopology X) (WeilConjectures.Etale.ProLim.stageObj i V l)) G q) :
    (WeilConjectures.Etale.ProLim.cmp (c := C) P hP i V q G l x).comp
        (Ext.mk₀ ((WeilConjectures.Etale.CohPb.pstarIso P).hom.app G)) (add_zero q) =
      (Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map (WeilConjectures.Etale.ProLim.canon P hP i V l))).comp
        (WeilConjectures.Etale.CohPb.pbExt P q G (WeilConjectures.Etale.ProLim.stageObj i V l) x) (zero_add q) := by
  rw [WeilConjectures.Etale.ProLim.cmp_apply, WeilConjectures.Etale.ProLim.theta, ← Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc_of_third_deg_zero, ← WeilConjectures.Etale.CohPb.pbExt_eq_pstar]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_relHBaseChange_of_site_square
    {X Y Xb Yb : Scheme.{0}} {g : X ⟶ Y} {p : Yb ⟶ Y}
    {b : Xb ⟶ Yb} {P : Xb ⟶ X} (H : IsPullback P b g p)
    {S : X.Etale} {W : Y.Etale} {M : Xb.Etale}
    (e : S ⟶ (FiniteFields.Etale.smallEtaleBaseChange g).obj W)
    (β : M ⟶ (FiniteFields.Etale.smallEtaleBaseChange P).obj S)
    (δ : M ⟶ (FiniteFields.Etale.smallEtaleBaseChange b).obj ((FiniteFields.Etale.smallEtaleBaseChange p).obj W))
    (hsquare : β ≫ (FiniteFields.Etale.smallEtaleBaseChange P).map e = δ ≫ (WeilConjectures.Etale.bcTau H).app W)
    (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X)
    (x : Ext (WeilConjectures.Etale.freeSheaf (Scheme.smallEtaleTopology X)
      ((FiniteFields.Etale.smallEtaleBaseChange g).obj W)) G q) :
    (Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map β)).comp
        (WeilConjectures.Etale.CohPb.pbExt P q G S ((Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map e)).comp x (zero_add q)))
        (zero_add q) =
      (Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map δ)).comp
        (WeilConjectures.Etale.relHBaseChange H q G W x) (zero_add q) := by
  -- Same proof as ShStalk.relHBaseChange_eq, without its unused section
  -- hypotheses on the two vertical morphisms. No new geometric input.
  have hrel : WeilConjectures.Etale.relHBaseChange H q G W x =
      (Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map ((WeilConjectures.Etale.bcTau H).app W))).comp
        (WeilConjectures.Etale.CohPb.pbExt P q G _ x) (zero_add q) := by
    rw [WeilConjectures.Etale.relHBaseChange_apply, WeilConjectures.Etale.CohPb.pbExt_apply, WeilConjectures.Etale.bcFree, Ext.mk₀_comp_mk₀_assoc]
  rw [WeilConjectures.Etale.CohPb.pbExt_naturality, hrel,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
    ← Functor.map_comp, ← Functor.map_comp, hsquare]

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option maxHeartbeats 400000

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Glue


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_nestedThreePullbacks_hom_ext
    {C : Type*} [Category C]
    {A B D E H J K L M N W : C}
    {a : A ⟶ B} {b : A ⟶ D} {f : B ⟶ E} {g : D ⟶ E}
    {c : B ⟶ H} {d : B ⟶ J} {u : H ⟶ K} {v : J ⟶ K}
    {e : H ⟶ L} {h : H ⟶ M} {r : L ⟶ N} {s : M ⟶ N}
    (outer : IsPullback a b f g) (middle : IsPullback c d u v)
    (inner : IsPullback e h r s) {x y : W ⟶ A}
    (hl : x ≫ a ≫ c ≫ e = y ≫ a ≫ c ≫ e)
    (hm : x ≫ a ≫ c ≫ h = y ≫ a ≫ c ≫ h)
    (hj : x ≫ a ≫ d = y ≫ a ≫ d)
    (hd : x ≫ b = y ≫ b) : x = y := by
  apply outer.hom_ext ?_ hd
  apply middle.hom_ext ?_ (by simpa only [Category.assoc] using hj)
  apply inner.hom_ext
  · simpa only [Category.assoc] using hl
  · simpa only [Category.assoc] using hm

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

set_option Elab.async false

set_option Elab.async false

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  (l : Over i)


private theorem finishBase_site_projTotal :
    (finishBase_siteL c g i V l).left ≫
      pullback.snd ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l)).hom
        (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) =
    (finishBase_siteR c g i V l).left ≫
      pullback.snd ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l)).hom
        (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) := by
  exact (MorphismProperty.Over.w (finishBase_siteL c g i V l)).trans
    (MorphismProperty.Over.w (finishBase_siteR c g i V l)).symm


private theorem finishBase_site_projX :
    (finishBase_siteL c g i V l).left ≫
      pullback.fst ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l)).hom
        (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) ≫
      pullback.snd (WeilConjectures.Etale.ProLim.stageObj i V l).hom g =
    (finishBase_siteR c g i V l).left ≫
      pullback.fst ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l)).hom
        (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) ≫
      pullback.snd (WeilConjectures.Etale.ProLim.stageObj i V l).hom g := by
  have h := congrArg (fun t => t ≫ pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))
    (finishBase_site_projTotal c g i V l)
  simpa only [Category.assoc, ← pullback.condition, FiniteFields.Etale.smallEtaleBaseChange_obj_hom] using h


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_canon_fibre_relBC :
    WeilConjectures.Etale.ProLim.canon (c := WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g)
      (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.TraceFormula.Glue.finishBase_totalCone_over c g)
      i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) l ≫
      (FiniteFields.Etale.smallEtaleBaseChange (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
        (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l).hom =
    (WeilConjectures.TraceFormula.Glue.finishBase_fibreLimitIso c g i V).hom ≫
      (FiniteFields.Etale.smallEtaleBaseChange (pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
        (WeilConjectures.Etale.ProLim.canon (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c)
          (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) i V l) ≫
      (WeilConjectures.Etale.bcTau (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k)))).app
        (WeilConjectures.Etale.ProLim.stageObj i V l) := by
  change finishBase_siteL c g i V l = finishBase_siteR c g i V l
  apply MorphismProperty.Over.Hom.ext
  exact WeilConjectures.TraceFormula.Glue.finishBase_nestedThreePullbacks_hom_ext
    (IsPullback.of_hasPullback ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l)).hom
      (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))))
    (IsPullback.of_hasPullback (WeilConjectures.Etale.ProLim.stageObj i V l).hom g)
    (IsPullback.of_hasPullback V.hom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left)
    (finishBase_site_projV c g i V l) (finishBase_site_projStage c g i V l)
    (finishBase_site_projX c g i V l) (finishBase_site_projTotal c g i V l)

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

open WeilConjectures.Etale.CohPb

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y] (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  [CompactSpace V.left] [QuasiSeparatedSpace V.left]

theorem _root_.solution (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X)
    (l : Over i)
    (x : Ext (WeilConjectures.Etale.freeSheaf (Scheme.smallEtaleTopology X)
      ((FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l))) G q) :
    (Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map (WeilConjectures.TraceFormula.Glue.finishBase_fibreLimitIso c g i V).hom)).comp
      ((WeilConjectures.TraceFormula.Glue.rawLan_relHMate (IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))) q G).app
        (op (WeilConjectures.Etale.ProLim.limObj (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) i V))
        ((WeilConjectures.Etale.ProLim.lanObjIso (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_isLimit c) (pullback.fst c (WeilConjectures.Etale.toBase k))
          (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) i V (WeilConjectures.Etale.relHPre g q G)).inv
          (colimit.ι (WeilConjectures.Etale.ProLim.stageF (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c)
            (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c)
            i V (WeilConjectures.Etale.relHPre g q G)) (op l) x))) (zero_add q) =
    (WeilConjectures.Etale.ProLim.cmp (c := WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g) (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))
      (WeilConjectures.TraceFormula.Glue.finishBase_totalCone_over c g) i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) q G l
      ((Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map
        (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l).hom)).comp x (zero_add q))).comp
      (Ext.mk₀ ((WeilConjectures.Etale.CohPb.pstarIso (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))).hom.app G))
      (add_zero q) := by
  let H := IsPullback.of_hasPullback g (pullback.fst c (WeilConjectures.Etale.toBase k))
  let e := (WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso c g i V l).hom
  let β := WeilConjectures.Etale.ProLim.canon (c := WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g)
    (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.TraceFormula.Glue.finishBase_totalCone_over c g)
      i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) l
  let δ := (WeilConjectures.TraceFormula.Glue.finishBase_fibreLimitIso c g i V).hom ≫
    (FiniteFields.Etale.smallEtaleBaseChange (pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)))).map
      (WeilConjectures.Etale.ProLim.canon (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) (pullback.fst c (WeilConjectures.Etale.toBase k))
        (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) i V l)
  have hsq : β ≫ (FiniteFields.Etale.smallEtaleBaseChange (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)))).map e =
      δ ≫ (WeilConjectures.Etale.bcTau H).app (WeilConjectures.Etale.ProLim.stageObj i V l) :=
    WeilConjectures.TraceFormula.Glue.finishBase_canon_fibre_relBC c g i V l
  have hread := WeilConjectures.TraceFormula.Glue.finishBase_relHBaseChange_of_site_square H e β δ hsq q G x
  have hcmp := WeilConjectures.TraceFormula.Glue.finishBase_cmp_eq_pbExt (C := WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g)
    (pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.TraceFormula.Glue.finishBase_totalCone_over c g)
    i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) q G l
    ((Ext.mk₀ ((WeilConjectures.Etale.freeSheafFunctor _).map e)).comp x (zero_add q))
  rw [WeilConjectures.TraceFormula.Glue.finishBase_rawLanMate_on_injection c g i V q G l x]
  -- relH's restriction map is precomposition by the free-sheaf map;
  -- combine its two precompositions into δ, then apply the compiled readback.
  rw [WeilConjectures.Etale.relH_obj_map_apply, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp]
  exact (hcmp.trans hread).symm

end WeilConjectures.TraceFormula.Glue

end

end
