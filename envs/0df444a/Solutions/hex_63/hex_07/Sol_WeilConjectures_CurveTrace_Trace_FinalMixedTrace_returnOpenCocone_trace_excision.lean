-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCocone_trace_excision
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:33:50.419191+00:00
-- url     : https://prove2.me/submissions/1868a585-e00e-492b-b196-0c1d29f2e3a6

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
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
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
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
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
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
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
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
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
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
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_f0.hex_cf.Def_WeilConjectures_CurveTrace_PerfectConeExplicitInverse
import Definitions.hex_86.hex_0e.Def_WeilConjectures_CurveTrace_PerfectConeMapDiagonals
import Definitions.hex_13.hex_33.Def_WeilConjectures_CurveTrace_PerfectConeTransferredTrace
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
import Definitions.hex_a9.hex_fa.Def_WeilConjectures_CurveTrace_PerfectConstantCurveConeHomotopy
import Definitions.hex_14.hex_07.Def_WeilConjectures_CurveTrace_PerfectConstantCurveExcisionCone
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_54.hex_e4.Def_WeilConjectures_CurveTrace_PerfectHomotopyPowerTransport
import Definitions.hex_2b.hex_af.Def_WeilConjectures_CurveTrace_PerfectMappingConeTerms
import Definitions.hex_2d.hex_cb.Def_WeilConjectures_CurveTrace_PerfectShiftedComplex
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_49.hex_a1.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionActions
import Definitions.hex_e0.hex_85.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionCone
import Definitions.hex_2e.hex_18.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionLinear
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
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
import Theorems.hex_0d.hex_ef.Thm_WeilConjectures_CurveTrace_ConeMapDiagonals_mapOfHomotopy
import Theorems.hex_61.hex_86.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopy
import Theorems.hex_29.hex_f7.Thm_WeilConjectures_CurveTrace_altTrace_mappingCone_of_diagonals
import Theorems.hex_b5.hex_d9.Thm_WeilConjectures_CurveTrace_mappingCone_isBounded
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeFiniteBoundary
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeOpenFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeOpenProjective
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeProperFinite
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeProperProjective

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {V : Type*} [Category* V] [Preadditive V] {I : Type*} {s : ComplexShape I}
  {C D : HomologicalComplex V s} (e : HomotopyEquiv C D) (φ : End D)

variable {R : Type*} [Ring R]
  {P K : CochainComplex (ModuleCat R) ℤ}
  [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)]

theorem _root_.WeilConjectures.CurveTrace.altTrace_transportEnd_pow (e : HomotopyEquiv P K) (φ : End K)
    (hP : WeilConjectures.CurveTrace.IsBounded P) (n : ℕ) :
    WeilConjectures.CurveTrace.altTrace ((End.of (e.hom ≫ φ ≫ e.inv)) ^ n) = WeilConjectures.CurveTrace.altTrace (e.hom ≫ (φ ^ n) ≫ e.inv) :=
  WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hP (WeilConjectures.CurveTrace.homotopy_transportEnd_pow e φ n)

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Finite R (C.X q)] [∀ q, Module.Projective R (C.X q)] (s : ℤ)

local instance _root_.WeilConjectures.CurveTrace.shiftedTraceFinite (q : ℤ) : Module.Finite R ((C⟦s⟧).X q) :=
  WeilConjectures.CurveTrace.shiftedComplex_finite C s q

local instance _root_.WeilConjectures.CurveTrace.shiftedTraceProjective (q : ℤ) : Module.Projective R ((C⟦s⟧).X q) :=
  WeilConjectures.CurveTrace.shiftedComplex_projective C s q

theorem _root_.WeilConjectures.CurveTrace.degTrace_shift (a : C ⟶ C) (q : ℤ) :
    WeilConjectures.CurveTrace.degTrace (a⟦s⟧') q = WeilConjectures.CurveTrace.degTrace a (q + s) := rfl

theorem _root_.WeilConjectures.CurveTrace.finsum_negOnePow_shift_pred {A : Type*} [AddCommGroup A] (u : ℤ → A) :
    (∑ᶠ q : ℤ, (q.negOnePow : ℤ) • u (q - 1)) =
      -(∑ᶠ q : ℤ, (q.negOnePow : ℤ) • u q) := by
  have h := finsum_comp_equiv (Equiv.addRight (1 : ℤ))
    (f := fun q : ℤ => (q.negOnePow : ℤ) • u (q - 1))
  simpa only [Equiv.coe_addRight, add_sub_cancel_right, Int.negOnePow_succ,
    Units.val_neg, neg_smul, finsum_neg_distrib] using h.symm

theorem _root_.WeilConjectures.CurveTrace.altTrace_shift_neg_one (a : C ⟶ C) : WeilConjectures.CurveTrace.altTrace (a⟦(-1 : ℤ)⟧') = -WeilConjectures.CurveTrace.altTrace a := by
  unfold WeilConjectures.CurveTrace.altTrace
  simp_rw [WeilConjectures.CurveTrace.degTrace_shift]
  simpa only [sub_eq_add_neg] using WeilConjectures.CurveTrace.finsum_negOnePow_shift_pred (fun q => WeilConjectures.CurveTrace.degTrace a q)

end WeilConjectures.CurveTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Correction

variable {C : Type*} [Category* C] [Preadditive C]
  {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L)

end Correction

variable {R : Type*} [Ring R]
  {K₁ L₁ K₂ L₂ : CochainComplex (ModuleCat R) ℤ} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
  (a : HomotopyEquiv K₁ K₂) (b : HomotopyEquiv L₁ L₂)
  (H : Homotopy (f ≫ b.hom) (a.hom ≫ g))
  (e : HomotopyEquiv (mappingCone f) (mappingCone g))
  (he : e.hom = mappingCone.mapOfHomotopy H)
  [∀ q, Module.Finite R (K₁.X q)] [∀ q, Module.Projective R (K₁.X q)]
  [∀ q, Module.Finite R (L₁.X q)] [∀ q, Module.Projective R (L₁.X q)]

local instance _root_.WeilConjectures.CurveTrace.transferredConeTraceFinite (q : ℤ) : Module.Finite R ((mappingCone f).X q) :=
  WeilConjectures.CurveTrace.mappingConeTerm_finite f q

local instance _root_.WeilConjectures.CurveTrace.transferredConeTraceProjective (q : ℤ) : Module.Projective R ((mappingCone f).X q) :=
  WeilConjectures.CurveTrace.mappingConeTerm_projective f q

include he in
theorem _root_.WeilConjectures.CurveTrace.altTrace_cone_actual_transfer {φ : End (mappingCone g)} {x : End K₂} {y : End L₂}
    (hφ : WeilConjectures.CurveTrace.ConeMapDiagonals g g φ x y) (hK : WeilConjectures.CurveTrace.IsBounded K₁) (hL : WeilConjectures.CurveTrace.IsBounded L₁) :
    WeilConjectures.CurveTrace.altTrace (e.hom ≫ φ ≫ e.inv) =
      WeilConjectures.CurveTrace.altTrace (b.hom ≫ y ≫ b.inv) - WeilConjectures.CurveTrace.altTrace (a.hom ≫ x ≫ a.inv) := by
  let A := 𝟙 K₁ + 𝟙 K₁ - a.hom ≫ a.inv
  let B := 𝟙 L₁ + 𝟙 L₁ - b.hom ≫ b.inv
  let u := mappingCone.mapOfHomotopy H
  let v := WeilConjectures.CurveTrace.coneComparisonReverseMap a b H
  let c := WeilConjectures.CurveTrace.coneComparisonCorrectedInverse a b H
  have hu := WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy H
  have hv := WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy (WeilConjectures.CurveTrace.coneComparisonReverseSquare a b H)
  have hc : WeilConjectures.CurveTrace.ConeMapDiagonals g f c (a.inv ≫ A) (b.inv ≫ B) :=
    hv.comp (((WeilConjectures.CurveTrace.ConeMapDiagonals.id (f := f)).add WeilConjectures.CurveTrace.ConeMapDiagonals.id).sub (hu.comp hv))
  have hd := (hu.comp hφ).comp hc
  have ha : WeilConjectures.CurveTrace.altTrace (a.hom ≫ x ≫ a.inv ≫ A) = WeilConjectures.CurveTrace.altTrace (a.hom ≫ x ≫ a.inv) :=
    WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hK (by
      simpa only [A, Category.assoc] using
        (WeilConjectures.CurveTrace.homotopyEquivInverseCorrection a).compLeftId (a.hom ≫ x ≫ a.inv))
  have hb : WeilConjectures.CurveTrace.altTrace (b.hom ≫ y ≫ b.inv ≫ B) = WeilConjectures.CurveTrace.altTrace (b.hom ≫ y ≫ b.inv) :=
    WeilConjectures.CurveTrace.altTrace_eq_of_homotopy hL (by
      simpa only [B, Category.assoc] using
        (WeilConjectures.CurveTrace.homotopyEquivInverseCorrection b).compLeftId (b.hom ≫ y ≫ b.inv))
  calc
    _ = WeilConjectures.CurveTrace.altTrace ((u ≫ φ) ≫ c) := WeilConjectures.CurveTrace.altTrace_eq_of_homotopy (WeilConjectures.CurveTrace.mappingCone_isBounded f hK hL) (by
      simpa only [he, u, c, Category.assoc] using
        ((WeilConjectures.CurveTrace.coneComparisonCorrectedInverseHomotopy a b H e he).symm.compLeft (u ≫ φ)))
    _ = WeilConjectures.CurveTrace.altTrace ((b.hom ≫ y) ≫ b.inv ≫ B) - WeilConjectures.CurveTrace.altTrace ((a.hom ≫ x) ≫ a.inv ≫ A) :=
      WeilConjectures.CurveTrace.altTrace_mappingCone_of_diagonals hd hK hL
    _ = _ := by simpa only [Category.assoc] using congrArg₂ (· - ·) hb ha

include he in
theorem _root_.WeilConjectures.CurveTrace.altTrace_cone_actual_transfer_pow {φ : End (mappingCone g)} {x : End K₂} {y : End L₂}
    (hφ : WeilConjectures.CurveTrace.ConeMapDiagonals g g φ x y) (hK : WeilConjectures.CurveTrace.IsBounded K₁) (hL : WeilConjectures.CurveTrace.IsBounded L₁) (r : ℕ) :
    WeilConjectures.CurveTrace.altTrace ((End.of (e.hom ≫ φ ≫ e.inv)) ^ r) =
      WeilConjectures.CurveTrace.altTrace (b.hom ≫ (y ^ r) ≫ b.inv) - WeilConjectures.CurveTrace.altTrace (a.hom ≫ (x ^ r) ≫ a.inv) := by
  rw [WeilConjectures.CurveTrace.altTrace_transportEnd_pow e φ (WeilConjectures.CurveTrace.mappingCone_isBounded f hK hL) r]
  exact WeilConjectures.CurveTrace.altTrace_cone_actual_transfer a b H e he (hφ.pow r) hK hL

local instance _root_.WeilConjectures.CurveTrace.transferredCoconeTraceFinite (q : ℤ) :
    Module.Finite R (((mappingCone f)⟦(-1 : ℤ)⟧).X q) := WeilConjectures.CurveTrace.shiftedComplex_finite (mappingCone f) (-1) q

local instance _root_.WeilConjectures.CurveTrace.transferredCoconeTraceProjective (q : ℤ) :
    Module.Projective R (((mappingCone f)⟦(-1 : ℤ)⟧).X q) := WeilConjectures.CurveTrace.shiftedComplex_projective (mappingCone f) (-1) q

include he in
theorem _root_.WeilConjectures.CurveTrace.altTrace_cocone_actual_transfer_pow {φ : End (mappingCone g)} {x : End K₂} {y : End L₂}
    (hφ : WeilConjectures.CurveTrace.ConeMapDiagonals g g φ x y) (hK : WeilConjectures.CurveTrace.IsBounded K₁) (hL : WeilConjectures.CurveTrace.IsBounded L₁) (r : ℕ) :
    WeilConjectures.CurveTrace.altTrace ((End.of ((e.hom ≫ φ ≫ e.inv)⟦(-1 : ℤ)⟧')) ^ r) =
      WeilConjectures.CurveTrace.altTrace (a.hom ≫ (x ^ r) ≫ a.inv) - WeilConjectures.CurveTrace.altTrace (b.hom ≫ (y ^ r) ≫ b.inv) := by
  have hp := ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat R) ℤ) (-1 : ℤ)).mapEnd
    (mappingCone f)).map_pow (End.of (e.hom ≫ φ ≫ e.inv)) r
  change WeilConjectures.CurveTrace.altTrace (((CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapEnd _) _ ^ r) = _
  rw [← hp]
  change WeilConjectures.CurveTrace.altTrace (((End.of (e.hom ≫ φ ≫ e.inv)) ^ r)⟦(-1 : ℤ)⟧') = _
  rw [WeilConjectures.CurveTrace.altTrace_shift_neg_one, WeilConjectures.CurveTrace.altTrace_cone_actual_transfer_pow a b H e he hφ hK hL r]
  abel

end WeilConjectures.CurveTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceProjective
attribute [local instance] WeilConjectures.CurveTrace.transferredCoconeTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.transferredCoconeTraceProjective
attribute [local instance] WeilConjectures.CurveTrace.transferredConeTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.transferredConeTraceProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

theorem _root_.WeilConjectures.CurveTrace.constantCurvePerfect_support (q : ℤ) (hq : q < 0 ∨ 2 < q) :
    IsZero ((WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M).X q) :=
  (WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor n).map_isZero
    ((WeilConjectures.CurveTrace.constantCurveActionModel c n hn M).support q hq)

theorem _root_.WeilConjectures.CurveTrace.constantCurvePerfect_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M) := by
  refine ⟨{0, 1, 2}, fun q hq => ?_⟩
  have hq' : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by simpa using hq
  exact ModuleCat.subsingleton_of_isZero (WeilConjectures.CurveTrace.constantCurvePerfect_support c n hn M q (by omega))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceProjective
attribute [local instance] WeilConjectures.CurveTrace.transferredCoconeTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.transferredCoconeTraceProjective
attribute [local instance] WeilConjectures.CurveTrace.transferredConeTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.transferredConeTraceProjective
noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hF : n • 𝟙 F = 0) (M : ModuleCat.{1} (ZMod n))
  (i : F ≅ WeilConjectures.Etale.const Z (AddCommGrpCat.of M))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

theorem _root_.WeilConjectures.CurveTrace.finitePointModuleModel_support (q : ℤ) (hq : q ≠ 0) :
    IsZero ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) :=
  isZero_single_obj_X (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) q hq

end WeilConjectures.CurveTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.shiftedTraceProjective
attribute [local instance] WeilConjectures.CurveTrace.transferredCoconeTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.transferredCoconeTraceProjective
attribute [local instance] WeilConjectures.CurveTrace.transferredConeTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.transferredConeTraceProjective
noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex CochainComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

namespace WeilConjectures.CurveTrace.Trace.FinalMixedTrace

variable {K : Type} [Field K] [IsAlgClosed K] {U C : Scheme.{0}} [IsIntegral C]
  (d : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d] [IsProper d]
  (j : U ⟶ C) [IsOpenImmersion j] [Nonempty U]
  (a : Aut U) (b : Aut C) (h : j ≫ b.hom = a.hom ≫ j)
  (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

theorem _root_.solution :
    letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeBoundaryFinite d j n M
    letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeBoundaryProjective d j n M
    WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction d j a b h n hn M) =
      WeilConjectures.CurveTrace.altTrace ((WeilConjectures.CurveTrace.constantCurveSectionsEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M hn).hom ≫
        WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionMiddleAction j b n M ≫
        (WeilConjectures.CurveTrace.constantCurveSectionsEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M hn).inv) -
      WeilConjectures.CurveTrace.altTrace ((WeilConjectures.CurveTrace.constantExcisionClosedEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M).hom ≫
        WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionBoundaryAction j a b h n M ≫
        (WeilConjectures.CurveTrace.constantExcisionClosedEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M).inv) := by
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeBoundaryFinite d j n M
  letI := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeBoundaryProjective d j n M
  let i := (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
  let S := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M
  let A := WeilConjectures.CurveTrace.constantCurveSectionsEquiv i d n M hn
  let B := WeilConjectures.CurveTrace.constantExcisionClosedEquiv i d n M
  let E := WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv i d n hn M
  have hE : E.hom = mappingCone.mapOfHomotopy (WeilConjectures.CurveTrace.constantCurveBoundaryMap_square i d n M hn) :=
    WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv_hom i d n hn M
  have hBound : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme
      (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M _)) := by
    refine ⟨{0}, fun q hq => ?_⟩
    exact ModuleCat.subsingleton_of_isZero
      (WeilConjectures.CurveTrace.finitePointModuleModel_support _ n _ q (by simpa only [Finset.mem_singleton] using hq))
  have hd := WeilConjectures.CurveTrace.ConeMapDiagonals.mapOfHomotopy
    (Homotopy.ofEq (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_middle_boundary_square j a b h n M))
  have ht := WeilConjectures.CurveTrace.altTrace_cocone_actual_transfer_pow A B (WeilConjectures.CurveTrace.constantCurveBoundaryMap_square i d n M hn)
    E hE hd (WeilConjectures.CurveTrace.constantCurvePerfect_bounded d n hn M) hBound 1
  simpa only [WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction, WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionConeAction, mappingCone.map_eq_mapOfHomotopy,
    pow_one, i, S, A, B, E] using ht

end WeilConjectures.CurveTrace.Trace.FinalMixedTrace

end

end
