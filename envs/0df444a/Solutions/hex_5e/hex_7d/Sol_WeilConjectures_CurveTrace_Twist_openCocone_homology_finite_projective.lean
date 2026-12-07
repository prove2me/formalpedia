-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.openCocone_homology_finite_projective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:25:01.320104+00:00
-- url     : https://prove2.me/submissions/5df5c4c3-065c-49df-b2cc-c635f13a19b9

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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_a6.hex_70.Def_WeilConjectures_CurveTrace_TwistRootCurveCohomology
import Definitions.hex_07.hex_1d.Def_WeilConjectures_CurveTrace_TwistRootOpenHomology
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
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
import Theorems.hex_a0.hex_6e.Thm_WeilConjectures_CurveTrace_Twist_boundary_restriction_injective_coker_projective
import Theorems.hex_95.hex_7a.Thm_WeilConjectures_CurveTrace_Twist_openBoundaryModel_homology_subsingleton_of_isEmpty
import Theorems.hex_dd.hex_01.Thm_WeilConjectures_CurveTrace_Twist_rootCurveHfin_finite
import Theorems.hex_68.hex_9b.Thm_WeilConjectures_CurveTrace_Twist_rootCurveHfin_free
import Theorems.hex_2f.hex_4d.Thm_WeilConjectures_CurveTrace_Twist_rootModel_zero_outside
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Twist.openHomologyBoundaryFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.openHomologyLevelNeZero

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section General

variable (Y : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable (P : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ)
  (i : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν))))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))

variable (φ : End P) (f : Y ⟶ Y) [IsIso f]
  (hf : DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f
      (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν)) (WeilConjectures.Etale.constIso f (WeilConjectures.Etale.Lam ℓ ν)).hom) ≫ i.hom = i.hom ≫
    DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ))

end General

section Curve

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable (P : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ)
  (i : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const C (WeilConjectures.Etale.Lam ℓ ν))))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))

include d i hℓp in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootModel_homology_free (q : ℤ) : Module.Free (ZMod (ℓ ^ (ν + 1))) (P.homology q) := by
  by_cases hq : q < 0
  · have := WeilConjectures.CurveTrace.Twist.rootModel_zero_outside p d ℓ hℓp ν P i q (Or.inl hq)
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have := WeilConjectures.CurveTrace.Twist.rootCurveHfin_free p d ℓ hℓp ν q
    exact Module.Free.of_equiv (WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q).symm

include d i hℓp in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootModel_homology_finite (q : ℤ) : Module.Finite (ZMod (ℓ ^ (ν + 1))) (P.homology q) := by
  by_cases hq : q < 0
  · have := WeilConjectures.CurveTrace.Twist.rootModel_zero_outside p d ℓ hℓp ν P i q (Or.inl hq)
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have := WeilConjectures.CurveTrace.Twist.rootCurveHfin_finite p d ℓ hℓp ν q
    exact Module.Finite.equiv (WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q).symm

end Curve

end WeilConjectures.CurveTrace.Twist

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y]
  (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem _root_.WeilConjectures.CurveTrace.Twist.openTriangle_distinguished :
    DerivedCategory.Q.mapTriangle.obj (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp) ∈ distTriang _ :=
  DerivedCategory.mappingCocone_triangle_distinguished _


theorem _root_.WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_subsingleton (q : ℤ) (hq : q ≠ 0) :
    Subsingleton ((WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology q) :=
  ModuleCat.subsingleton_of_isZero
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ q hq)


theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_fst_injective_of (q : ℤ)
    (hB : Subsingleton ((WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology (q - 1))) :
    Function.Injective (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ q).hom := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (CochainComplex.homologyMap_exact₁_of_distTriang _ (WeilConjectures.CurveTrace.Twist.openTriangle_distinguished p d j ℓ ν hℓp)
      (q - 1) q (by lia))
  rw [← LinearMap.ker_eq_bot]
  refine (h.symm.trans ?_)
  exact LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by
    rw [@Subsingleton.elim _ hB x 0, map_zero, LinearMap.zero_apply])

theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_fst_injective (q : ℤ) (hq : q - 1 ≠ 0) :
    Function.Injective (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ q).hom :=
  WeilConjectures.CurveTrace.Twist.cocone_homology_fst_injective_of p d j ℓ ν hℓp q
    (WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_subsingleton j ℓ ν (q - 1) hq)


theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_fst_surjective_of (q : ℤ)
    (hB : Subsingleton ((WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology q)) :
    Function.Surjective (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ q).hom := by
  have h := (ShortComplex.moduleCat_exact_iff _).1
    (CochainComplex.homologyMap_exact₂_of_distTriang _ (WeilConjectures.CurveTrace.Twist.openTriangle_distinguished p d j ℓ ν hℓp) q)
  intro y
  exact h y (@Subsingleton.elim _ hB _ _)

theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_fst_surjective (q : ℤ) (hq : q ≠ 0) :
    Function.Surjective (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ q).hom :=
  WeilConjectures.CurveTrace.Twist.cocone_homology_fst_surjective_of p d j ℓ ν hℓp q
    (WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_subsingleton j ℓ ν q hq)


theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_iso_of_ne (q : ℤ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    Nonempty ((WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology q ≃ₗ[ZMod (ℓ ^ (ν + 1))]
      (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology q) :=
  ⟨LinearEquiv.ofBijective (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ q).hom
    ⟨WeilConjectures.CurveTrace.Twist.cocone_homology_fst_injective p d j ℓ ν hℓp q (by lia),
      WeilConjectures.CurveTrace.Twist.cocone_homology_fst_surjective p d j ℓ ν hℓp q h0⟩⟩


theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_zero_of_injective
    (hr : Function.Injective (homologyMap (WeilConjectures.CurveTrace.Twist.openBoundaryMap p d j ℓ ν hℓp) 0).hom) :
    Subsingleton ((WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology 0) := by
  refine ⟨fun x y => ?_⟩
  have hz (z : (WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology 0) : z = 0 := by
    apply WeilConjectures.CurveTrace.Twist.cocone_homology_fst_injective p d j ℓ ν hℓp 0 (by lia)
    rw [map_zero]
    apply hr
    rw [map_zero]
    exact ShortComplex.moduleCat_zero_apply (ShortComplex.mk _ _
      (CochainComplex.homologyMap_comp_eq_zero_of_distTriang _
        (WeilConjectures.CurveTrace.Twist.openTriangle_distinguished p d j ℓ ν hℓp) 0)) z
  rw [hz x, hz y]


theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_one_exact :
    ∃ (u : (WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology 0 →ₗ[ZMod (ℓ ^ (ν + 1))]
        (WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology 1)
      (v : (WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology 1 →ₗ[ZMod (ℓ ^ (ν + 1))]
        (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology 1),
      Function.Surjective v ∧ LinearMap.range u = LinearMap.ker v ∧
        LinearMap.ker u = LinearMap.range (homologyMap (WeilConjectures.CurveTrace.Twist.openBoundaryMap p d j ℓ ν hℓp) 0).hom :=
  ⟨(CochainComplex.homologyδOfTriangle (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp) 0 1).hom,
    (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ 1).hom,
    WeilConjectures.CurveTrace.Twist.cocone_homology_fst_surjective p d j ℓ ν hℓp 1 (by lia),
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      (CochainComplex.homologyMap_exact₁_of_distTriang _
        (WeilConjectures.CurveTrace.Twist.openTriangle_distinguished p d j ℓ ν hℓp) 0 1),
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
      (CochainComplex.homologyMap_exact₃_of_distTriang _
        (WeilConjectures.CurveTrace.Twist.openTriangle_distinguished p d j ℓ ν hℓp) 0 1)).symm⟩


theorem _root_.WeilConjectures.CurveTrace.Twist.cocone_homology_iso_of_isEmpty (he : IsEmpty (WeilConjectures.CurveTrace.Twist.openBoundaryPoints d j)) (q : ℤ) :
    Nonempty ((WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology q ≃ₗ[ZMod (ℓ ^ (ν + 1))]
      (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology q) :=
  ⟨LinearEquiv.ofBijective (homologyMap (WeilConjectures.CurveTrace.Twist.openTriangle p d j ℓ ν hℓp).mor₁ q).hom
    ⟨WeilConjectures.CurveTrace.Twist.cocone_homology_fst_injective_of p d j ℓ ν hℓp q
        (WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_subsingleton_of_isEmpty d j ℓ ν he (q - 1)),
      WeilConjectures.CurveTrace.Twist.cocone_homology_fst_surjective_of p d j ℓ ν hℓp q
        (WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_subsingleton_of_isEmpty d j ℓ ν he q)⟩⟩

include hℓp in

theorem _root_.WeilConjectures.CurveTrace.Twist.openProperModel_homology (q : ℤ) :
    Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology q) ∧
      Module.Free (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology q) :=
  ⟨WeilConjectures.CurveTrace.Twist.rootModel_homology_finite p d ℓ hℓp ν (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp)
      (WeilConjectures.CurveTrace.constantCurvePerfectDerivedIso d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) q,
    WeilConjectures.CurveTrace.Twist.rootModel_homology_free p d ℓ hℓp ν (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp)
      (WeilConjectures.CurveTrace.constantCurvePerfectDerivedIso d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) q⟩

include d in

theorem _root_.WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_zero_finite :
    Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology 0) := by
  haveI := WeilConjectures.CurveTrace.finitePointConstantSections_moduleFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d)
    (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme
      (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) (ℓ ^ (ν + 1))
    (WeilConjectures.CurveTrace.constantModuleKilled (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) _)
    (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) (Iso.refl _)
  exact Module.Finite.equiv (singleObjHomologySelfIso (ComplexShape.up ℤ) 0
    (WeilConjectures.CurveTrace.finitePointSectionsModule (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme
      (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) (ℓ ^ (ν + 1))
      (WeilConjectures.CurveTrace.constantModuleKilled (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) _))).symm.toLinearEquiv

theorem _root_.solution (q : ℤ) :
    Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology q) ∧
      Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology q) := by
  by_cases hne : Nonempty (WeilConjectures.CurveTrace.Twist.openBoundaryPoints d j)
  swap
  · obtain ⟨e⟩ := WeilConjectures.CurveTrace.Twist.cocone_homology_iso_of_isEmpty p d j ℓ ν hℓp (not_nonempty_iff.1 hne) q
    obtain ⟨hPf, hPp⟩ := WeilConjectures.CurveTrace.Twist.openProperModel_homology p d ℓ ν hℓp q
    haveI := hPf
    haveI : Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology q) :=
      Module.Projective.of_free
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
  obtain ⟨hr, hcoker⟩ := WeilConjectures.CurveTrace.Twist.boundary_restriction_injective_coker_projective p d j ℓ ν hℓp hne
  by_cases h0 : q = 0
  · subst q
    haveI := WeilConjectures.CurveTrace.Twist.cocone_homology_zero_of_injective p d j ℓ ν hℓp hr
    exact ⟨Module.Finite.of_finite, inferInstance⟩
  by_cases h1 : q = 1
  · subst q
    obtain ⟨u, v, hv, huv, hku⟩ := WeilConjectures.CurveTrace.Twist.cocone_homology_one_exact p d j ℓ ν hℓp
    obtain ⟨hPf, hPp⟩ := WeilConjectures.CurveTrace.Twist.openProperModel_homology p d ℓ ν hℓp 1
    haveI := hPf
    haveI : Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology 1) :=
      Module.Projective.of_free
    obtain ⟨s, hs⟩ := Module.projective_lifting_property v LinearMap.id hv
    -- `ker v ≃ B⁰ ⧸ range r`
    let eK : ((WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology 0 ⧸
        LinearMap.range (homologyMap (WeilConjectures.CurveTrace.Twist.openBoundaryMap p d j ℓ ν hℓp) 0).hom) ≃ₗ[ZMod (ℓ ^ (ν + 1))]
        LinearMap.ker v :=
      (Submodule.quotEquivOfEq _ _ hku.symm).trans
        ((u.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ huv))
    haveI : Module.Projective (ZMod (ℓ ^ (ν + 1))) (LinearMap.ker v) := Module.Projective.of_equiv eK
    haveI : Module.Finite (ZMod (ℓ ^ (ν + 1))) (LinearMap.ker v) := by
      haveI : Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology 0 ⧸
          LinearMap.range (homologyMap (WeilConjectures.CurveTrace.Twist.openBoundaryMap p d j ℓ ν hℓp) 0).hom) := by
        haveI := WeilConjectures.CurveTrace.Twist.openBoundaryModel_homology_zero_finite d j ℓ ν
        infer_instance
      exact Module.Finite.equiv eK
    let φ : (WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology 1 →ₗ[ZMod (ℓ ^ (ν + 1))]
        LinearMap.ker v × (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology 1 :=
      LinearMap.prod ((LinearMap.id - s.comp v).codRestrict (LinearMap.ker v) (fun x => by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
          LinearMap.comp_apply]
        rw [← LinearMap.comp_apply v s, hs, LinearMap.id_apply, sub_self])) v
    let ψ : LinearMap.ker v × (WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology 1 →ₗ[ZMod (ℓ ^ (ν + 1))]
        (WeilConjectures.CurveTrace.Twist.openCoconeModel p d j ℓ ν hℓp).homology 1 :=
      LinearMap.coprod (LinearMap.ker v).subtype s
    have hψφ : ψ.comp φ = LinearMap.id := by
      ext x
      simp [φ, ψ]
    exact ⟨Module.Finite.of_surjective ψ (fun x => ⟨φ x, congrArg (fun g => g x) hψφ⟩),
      Module.Projective.of_split φ ψ hψφ⟩
  obtain ⟨e⟩ := WeilConjectures.CurveTrace.Twist.cocone_homology_iso_of_ne p d j ℓ ν hℓp q h0 h1
  obtain ⟨hPf, hPp⟩ := WeilConjectures.CurveTrace.Twist.openProperModel_homology p d ℓ ν hℓp q
  haveI := hPf
  haveI : Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp).homology q) :=
    Module.Projective.of_free
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

end WeilConjectures.CurveTrace.Twist

end

end
