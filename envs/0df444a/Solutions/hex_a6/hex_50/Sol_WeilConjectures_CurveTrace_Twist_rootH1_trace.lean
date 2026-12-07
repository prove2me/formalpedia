-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.rootH1_trace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:23:03.463533+00:00
-- url     : https://prove2.me/submissions/ea6ff1f7-fd1b-4a74-bc08-f5530e874ad5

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
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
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
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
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
import Mathlib.NumberTheory.FunctionField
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
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_9f.hex_66.Def_WeilConjectures_CurveTrace_TwistRootCurveH1
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_88.hex_49.Def_WeilConjectures_Curve_WeilPairingFrob
import Definitions.hex_c9.hex_52.Def_WeilConjectures_Curve_WeilPairingLevels
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_15.hex_36.Def_WeilConjectures_Etale_GeomFrobPic
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
import Definitions.hex_94.hex_42.Def_WeilConjectures_Etale_TateMatrix
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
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
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_d5.hex_b5.Thm_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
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
import Theorems.hex_17.hex_d5.Thm_WeilConjectures_CurveTrace_Twist_rwbeta_adj
import Theorems.hex_67.hex_ae.Thm_WeilConjectures_Etale_H1muEquivPic_pullbackH
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_f0.hex_aa.Thm_WeilConjectures_Etale_isUnit_det_pairMatrix
import Theorems.hex_7d.hex_b9.Thm_WeilConjectures_Etale_pairMatrix_adj
import Theorems.hex_57.hex_00.Thm_WeilConjectures_Etale_trace_pow_eq_of_adj
import Theorems.hex_aa.hex_5b.Thm_WeilConjectures_Etale_trace_torsMap_pow
set_option autoImplicit false

section

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (ρ : K ≃+* K) (ψ : F ≃+* F) (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K F (ρ a))

lemma _root_.WeilConjectures.Curve.inv_smul_place (w : Place K F) :
    (WeilConjectures.Curve.semilinAut ρ ψ hψ)⁻¹ • w = (WeilConjectures.Curve.placeEquivT ρ ψ hψ).symm w := by
  apply Place.ext
  ext x
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    inv_inv]
  change ψ x ∈ w.toValuationSubring ↔ x ∈ (w.toValuationSubring.comap ψ.symm.symm.toRingHom)
  rw [ValuationSubring.mem_comap]
  rfl

lemma _root_.WeilConjectures.Curve.smul_divisor_semilinAut (D : Divisor K F) :
    WeilConjectures.Curve.semilinAut ρ ψ hψ • D = WeilConjectures.Curve.divTransport ρ ψ hψ D := by
  ext w
  rw [SemilinearAut.divisor_smul_apply, WeilConjectures.Curve.divTransport_apply, WeilConjectures.Curve.inv_smul_place]


theorem _root_.WeilConjectures.Curve.toPic_smul_semilinAut [HasPrincipalDivisors K F] (x : Pic0 K F) :
    WeilConjectures.Curve.toPic K F (WeilConjectures.Curve.semilinAut ρ ψ hψ • x) = WeilConjectures.Curve.picTransport ρ ψ hψ (WeilConjectures.Curve.toPic K F x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [SemilinearAut.pic0_smul_mk, WeilConjectures.Curve.toPic_mk, WeilConjectures.Curve.toPic_mk, WeilConjectures.Curve.picTransport_mk,
    SemilinearAut.coe_degZeroSMulHom, WeilConjectures.Curve.smul_divisor_semilinAut]

section Pair

variable {n : ℕ} [NeZero n] [HasPrincipalDivisors K F] (e : DivisorialWeilPairingData K F n)

end Pair

section Log

variable {L : Type*} [Field L] {n : ℕ} [NeZero n] {ζ : L} (hζ : IsPrimitiveRoot ζ n)

lemma _root_.WeilConjectures.Curve.eq_one_of_zlog_eq_zero {a : L} (ha : a ^ n = 1) (h : WeilConjectures.Curve.zlog hζ a = 0) : a = 1 := by
  rw [WeilConjectures.Curve.zlog_eq_iff hζ ha, ZMod.val_zero, pow_zero] at h
  exact h.symm

end Log

end WeilConjectures.Curve

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Twist

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))
  (N : ℕ) [NeZero N] {ζ ζ' : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot ζ' N) (m : ℕ)
  (hm : ζ' ^ m = ζ)

include hm in
lemma _root_.WeilConjectures.Etale.zetaHom_pow (k : ZMod N) : WeilConjectures.Etale.zetaHom N hζ k = m • WeilConjectures.Etale.zetaHom N hζ' k := by
  rw [← ZMod.natCast_zmod_val k, WeilConjectures.Etale.zetaHom_natCast, WeilConjectures.Etale.zetaHom_natCast, ← ofMul_pow]
  congr 1
  apply Units.ext
  simp only [WeilConjectures.Etale.zetaUnit, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← hm, ← pow_mul, ← pow_mul, mul_comm]

include hm in
lemma _root_.WeilConjectures.Etale.psi_pow : WeilConjectures.Etale.psi s N hζ = WeilConjectures.Etale.psi s N hζ' ≫ (m • 𝟙 (WeilConjectures.Etale.Gm X)).hom := by
  ext U k
  apply WeilConjectures.Etale.Gm.unit_injective
  change WeilConjectures.Etale.Gm.unit X (WeilConjectures.Etale.psiApp s N hζ U.unop k) =
    WeilConjectures.Etale.Gm.unit X ((m • 𝟙 (WeilConjectures.Etale.Gm X)).hom.app U (WeilConjectures.Etale.psiApp s N hζ' U.unop k))
  rw [WeilConjectures.Etale.Gm.nsmul_app, WeilConjectures.Etale.Gm.unit_nsmul, WeilConjectures.Etale.Gm.unit_psiApp, WeilConjectures.Etale.Gm.unit_psiApp, ← map_pow]
  congr 1
  rw [WeilConjectures.Etale.zetaHom_pow N hζ hζ' m hm, toMul_nsmul]

include hm in
lemma _root_.WeilConjectures.Etale.phiGm_pow : WeilConjectures.Etale.phiGm s N hζ = WeilConjectures.Etale.phiGm s N hζ' ≫ (m • 𝟙 (WeilConjectures.Etale.Gm X)) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (WeilConjectures.Etale.Gm X).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  rw [WeilConjectures.Etale.toSheafify_phiGm, WeilConjectures.Etale.psi_pow s N hζ hζ' m hm]
  erw [reassoc_of% WeilConjectures.Etale.toSheafify_phiGm s N hζ']

include hm in

lemma _root_.WeilConjectures.Etale.phi_pow : WeilConjectures.Etale.phi s N hζ = WeilConjectures.Etale.phi s N hζ' ≫ (m • 𝟙 (WeilConjectures.Etale.mu X N)) := by
  rw [← cancel_mono (kernel.ι (N • 𝟙 (WeilConjectures.Etale.Gm X))), WeilConjectures.Etale.phi_comp_ι s N hζ, Category.assoc,
    Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, WeilConjectures.Etale.phi_comp_ι s N hζ',
    WeilConjectures.Etale.phiGm_pow s N hζ hζ' m hm, Preadditive.comp_nsmul, Category.comp_id]

include hm in
lemma _root_.WeilConjectures.Etale.H_map_phi_pow (i : ℕ) (x : (WeilConjectures.Etale.constZN X N).H i) :
    Sheaf.H.map (WeilConjectures.Etale.phi s N hζ) i x = m • Sheaf.H.map (WeilConjectures.Etale.phi s N hζ') i x := by
  rw [WeilConjectures.Etale.phi_pow s N hζ hζ' m hm, Sheaf.H.map_comp_apply, WeilConjectures.Etale.H_map_nsmul_id]

end Twist

section General

end General

section Geom

end Geom

end WeilConjectures.Etale

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d] (m : ℕ) (b : Aut C)
  (hbase : b.hom ≫ d = d ≫ Spec.map (CommRingCat.ofHom
    ((iterateFrobeniusEquiv (AlgebraicClosure k) p m).symm.toRingHom)))

include hbase in

theorem _root_.WeilConjectures.CurveTrace.Twist.rootH1muEquivPic_pullback (n : ℕ) [NeZero n] (hn : (n : AlgebraicClosure k) ≠ 0)
    {ζ : AlgebraicClosure k} (hζ : IsPrimitiveRoot ζ n) (x : (WeilConjectures.Etale.constZN C n).H 1) :
    letI := WeilConjectures.Etale.ffAlg d
    (WeilConjectures.Etale.H1muEquivPic d n hn (Sheaf.H.map (WeilConjectures.Etale.phi d n hζ) 1 (WeilConjectures.Etale.pullbackH b.hom (WeilConjectures.Etale.ZN n) 1 x)) :
        Pic (AlgebraicClosure k) C.functionField) =
      (p ^ m) • WeilConjectures.Curve.picTransport (iterateFrobeniusEquiv (AlgebraicClosure k) p m).symm
        (WeilConjectures.Etale.psiFF b.hom) (WeilConjectures.Etale.psiFF_base b.hom d d _ hbase)
        (WeilConjectures.Etale.H1muEquivPic d n hn (Sheaf.H.map (WeilConjectures.Etale.phi d n hζ) 1 x)) := by
  let := WeilConjectures.Etale.ffAlg d
  have hσ : IsPrimitiveRoot (iterateFrobeniusEquiv (AlgebraicClosure k) p m ζ) n :=
    hζ.map_of_injective (RingEquiv.injective _)
  rw [WeilConjectures.Etale.H1muEquivPic_pullbackH b.hom d d _ hbase n hn hn hσ hζ (RingEquiv.symm_apply_apply _ _),
    WeilConjectures.Etale.H_map_phi_pow d n hσ hζ (p ^ m) (by simp [iterateFrobeniusEquiv_apply, iterateFrobenius_def]),
    map_nsmul, AddSubgroup.coe_nsmul, map_nsmul]

include hbase in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv_pullback (n : ℕ) [NeZero n] (hn : (n : AlgebraicClosure k) ≠ 0)
    {ζ : AlgebraicClosure k} (hζ : IsPrimitiveRoot ζ n) (x : (WeilConjectures.Etale.constZN C n).H 1) :
    letI := WeilConjectures.Etale.ffAlg d
    WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv d n hn hζ (WeilConjectures.Etale.pullbackH b.hom (WeilConjectures.Etale.ZN n) 1 x) =
      WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) n (WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv d n hn hζ x) := by
  let := WeilConjectures.Etale.ffAlg d
  have := WeilConjectures.Etale.hasPrincipalDivisors_ff d
  have := WeilConjectures.isCurveOver_functionField d
  apply (WeilConjectures.Curve.torsPicEquiv n (NeZero.ne n)).injective
  simp only [WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  apply Subtype.ext
  change (WeilConjectures.Etale.H1muEquivPic d n hn
      (Sheaf.H.map (WeilConjectures.Etale.phi d n hζ) 1 (WeilConjectures.Etale.pullbackH b.hom (WeilConjectures.Etale.ZN n) 1 x)) : Pic _ _) =
    WeilConjectures.Curve.toPic _ _ ((p ^ m) • (WeilConjectures.CurveTrace.Twist.rootSemilin p d m b hbase •
      (WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv d n hn hζ x : Pic0 (AlgebraicClosure k) C.functionField)))
  rw [WeilConjectures.CurveTrace.Twist.rootH1muEquivPic_pullback p d m b hbase n hn hζ x, map_nsmul, WeilConjectures.Curve.toPic_smul_semilinAut]
  congr 2
  exact (congrArg Subtype.val ((WeilConjectures.Curve.torsPicEquiv n (NeZero.ne n)).apply_symm_apply
    (WeilConjectures.Etale.H1muEquivPic d n hn (Sheaf.H.map (WeilConjectures.Etale.phi d n hζ) 1 x)))).symm

section Pairing

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : AlgebraicClosure k) ≠ 0)
  {ζ : ℕ → AlgebraicClosure k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1)))
  (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)
  {a : ℕ} (hcard : letI := WeilConjectures.Etale.ffAlg d
    ∀ ν, Nat.card (WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) (ℓ ^ (ν + 1))) = ℓ ^ (a * (ν + 1)))

variable (hdiv : letI := WeilConjectures.Etale.ffAlg d
  ∀ y : Pic0 (AlgebraicClosure k) C.functionField, ∃ x, ℓ • x = y)

theorem _root_.WeilConjectures.CurveTrace.Twist.risUnit_det_weilMatrix : IsUnit (WeilConjectures.CurveTrace.Twist.rweilMatrix p d ℓ hℓ hζ hζℓ hcard hdiv).det := by
  letI := WeilConjectures.Etale.ffAlg d
  have := WeilConjectures.isCurveOver_functionField d
  refine WeilConjectures.Etale.isUnit_det_pairMatrix _ _ _ _ fun ν x hx ↦ ?_
  have h0 : (WeilConjectures.CurveTrace.Twist.rwp p d ℓ hℓ hcard ν).toHom (WeilConjectures.CurveTrace.Twist.rToT d _ x) = (WeilConjectures.CurveTrace.Twist.rwp p d ℓ hℓ hcard ν).toHom 0 := by
    rw [map_zero]
    apply Additive.toMul.injective
    ext y
    obtain ⟨y', rfl⟩ := (WeilConjectures.CurveTrace.Twist.rToT_bijective d _).2 y
    rw [DivisorialWeilPairingData.toHom_apply_apply, toMul_zero, AddChar.one_apply]
    exact WeilConjectures.Curve.eq_one_of_zlog_eq_zero (hζ ν) (WeilConjectures.Curve.pair_pow_eq_one' _ _ _) (hx y')
  have := (WeilConjectures.CurveTrace.Twist.rexists_wp p d ℓ hℓ hcard ν).choose_spec.1 h0
  exact (WeilConjectures.CurveTrace.Twist.rToT_bijective d _).1 (this.trans (map_zero _).symm)

include hℓ hζ hζℓ hcard hdiv in

theorem _root_.WeilConjectures.CurveTrace.Twist.rtrace_tors_adj (ν : ℕ) :
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) _
        ((WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) (ℓ ^ (ν + 1))).toZModLinearMap (ℓ ^ (ν + 1))) =
      LinearMap.trace (ZMod (ℓ ^ (ν + 1))) _
        ((WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootInvPic p d m b hbase) (ℓ ^ (ν + 1))).toZModLinearMap (ℓ ^ (ν + 1))) := by
  letI := WeilConjectures.Etale.ffAlg d
  have h1 := WeilConjectures.Etale.trace_torsMap_pow hdiv hcard (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) ν 1
  have h2 := WeilConjectures.Etale.trace_torsMap_pow hdiv hcard (WeilConjectures.CurveTrace.Twist.rootInvPic p d m b hbase) ν 1
  simp only [pow_one] at h1 h2
  rw [h1, h2]
  congr 1
  simpa only [pow_one] using WeilConjectures.Etale.trace_pow_eq_of_adj
    (WeilConjectures.Etale.pairMatrix_adj hdiv hcard _ _ (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) (WeilConjectures.CurveTrace.Twist.rootInvPic p d m b hbase)
      (WeilConjectures.CurveTrace.Twist.rwbeta_adj p d m b hbase ℓ hℓ hζ hcard))
    (WeilConjectures.CurveTrace.Twist.risUnit_det_weilMatrix p d ℓ hℓ hζ hζℓ hcard hdiv) 1

end Pairing

include hbase in
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ) :
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.Hfin ℓ C ν 1)
      ((WeilConjectures.Etale.pullbackFin ℓ b.hom ν 1).toZModLinearMap _) =
    letI := WeilConjectures.Etale.ffAlg d
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) (Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)))
      ((DistribSMul.toAddMonoidHom (Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)))
        (WeilConjectures.CurveTrace.Twist.rootSemilin p d m b hbase)⁻¹).toZModLinearMap (ℓ ^ (ν + 1))) := by
  letI := WeilConjectures.Etale.ffAlg d
  have := WeilConjectures.Etale.hasPrincipalDivisors_ff d
  have := WeilConjectures.isCurveOver_functionField d
  have hℓ : (ℓ : AlgebraicClosure k) ≠ 0 := WeilConjectures.Etale.natCast_ne_zero_algebraicClosure p hℓp
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  obtain ⟨ζ, hζ, hζℓ⟩ := WeilConjectures.Etale.exists_compatible_roots (AlgebraicClosure k) hℓ
  have hdiv : ∀ y : Pic0 (AlgebraicClosure k) C.functionField, ∃ x, ℓ • x = y :=
    fun y => WeilConjectures.Etale.pic0_divisible d p ℓ (Fact.out : ℓ.Prime).ne_zero y
  have hcard := WeilConjectures.Etale.pic0_card d p (WeilConjectures.Etale.algebraicClosure_pow_eq_self p) ℓ hℓ
  set N := ℓ ^ (ν + 1)
  have hN := WeilConjectures.Etale.natCast_pow_ne_zero ℓ hℓ (ν + 1)
  let E0 : WeilConjectures.Etale.Hfin ℓ C ν 1 ≃+ WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) N :=
    WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv d N hN (hζ ν)
  let E : WeilConjectures.Etale.Hfin ℓ C ν 1 ≃ₗ[ZMod N] WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) N :=
    { E0 with map_smul' := (E0.toAddMonoidHom.toZModLinearMap N).map_smul }
  have h1 : E.conj ((WeilConjectures.Etale.pullbackFin ℓ b.hom ν 1).toZModLinearMap N) =
      (WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) N).toZModLinearMap N := by
    apply LinearMap.ext
    intro v
    change E0 (WeilConjectures.Etale.pullbackH b.hom (WeilConjectures.Etale.ZN N) 1 (E0.symm v)) =
      WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) N v
    have hp := WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv_pullback p d m b hbase N hN (hζ ν) (E0.symm v)
    refine hp.trans ?_
    exact congrArg (WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootH1Pic p d m b hbase) N) (E0.apply_symm_apply v)
  let TL : WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) N ≃ₗ[ZMod N]
      Pic0.torsion (AlgebraicClosure k) C.functionField N :=
    { (WeilConjectures.CurveTrace.Twist.rToT d N).toZModLinearMap N, Equiv.ofBijective _ (WeilConjectures.CurveTrace.Twist.rToT_bijective d N) with }
  have h3 : TL.conj ((WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootInvPic p d m b hbase) N).toZModLinearMap N) =
      (DistribSMul.toAddMonoidHom (Pic0.torsion (AlgebraicClosure k) C.functionField N)
        (WeilConjectures.CurveTrace.Twist.rootSemilin p d m b hbase)⁻¹).toZModLinearMap N := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := (WeilConjectures.CurveTrace.Twist.rToT_bijective d N).2 v
    change WeilConjectures.CurveTrace.Twist.rToT d N (WeilConjectures.Etale.torsMap (WeilConjectures.CurveTrace.Twist.rootInvPic p d m b hbase) N (TL.symm (TL w))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext rfl
  rw [← LinearMap.trace_conj' _ E, h1,
    WeilConjectures.CurveTrace.Twist.rtrace_tors_adj p d m b hbase ℓ hℓ hζ hζℓ hcard hdiv ν, ← LinearMap.trace_conj' _ TL, h3]

end WeilConjectures.CurveTrace.Twist

end

end
