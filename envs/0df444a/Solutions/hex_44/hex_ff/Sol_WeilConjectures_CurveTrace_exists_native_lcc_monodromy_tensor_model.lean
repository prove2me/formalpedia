-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_native_lcc_monodromy_tensor_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:45:31.49113+00:00
-- url     : https://prove2.me/submissions/a831aa13-e853-441b-9a86-c2197bfa325c

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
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
import Mathlib.Algebra.Group.Equiv.Opposite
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
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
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
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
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
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Iso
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
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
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
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_b8.hex_30.Def_WeilConjectures_CurveTrace_LccFrameDualFunctionals
import Definitions.hex_8d.hex_b5.Def_WeilConjectures_CurveTrace_LccFrameMonodromyCoefficient
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_05.hex_42.Def_WeilConjectures_CurveTrace_PerfectDescendedLccTensor
import Definitions.hex_5b.hex_32.Def_WeilConjectures_CurveTrace_PerfectDescendedTensor
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_4d.hex_e7.Def_WeilConjectures_CurveTrace_PerfectLccMonodromyTensor
import Definitions.hex_e3.hex_d3.Def_WeilConjectures_CurveTrace_PerfectMappedEndConjugation
import Definitions.hex_b2.hex_49.Def_WeilConjectures_CurveTrace_PerfectNativeGeometricFrobenius
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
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
import Theorems.hex_8c.hex_23.Thm_WeilConjectures_CurveTrace_Balanced_tensorComplex_isBounded
import Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular
import Theorems.hex_87.hex_af.Thm_WeilConjectures_CurveTrace_FrameShriek_nativeDescendedDerivedFrobenius_lcc_tensor_square
import Theorems.hex_1e.hex_34.Thm_WeilConjectures_CurveTrace_exists_finiteFrameCover
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.2.2.2 i hi

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower
  WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRight_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn) := by
  refine ⟨{0, 1, 2}, fun i hi => ?_⟩
  apply ModuleCat.subsingleton_of_isZero
  exact (WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)).map_isZero
    (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support c U R n hn i (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      omega))

section Coefficient

variable (N : Type) [AddCommGroup N] [Module (ZMod n) N]
  [Module (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N] [IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N]

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N) :=
  WeilConjectures.CurveTrace.Balanced.tensorComplex_isBounded (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N
    (WeilConjectures.CurveTrace.FrameShriek.descendedRight_bounded c U R n hn)

end Coefficient

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Opens) [Nonempty U.toScheme]
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (n : ℕ) [NeZero n] (hL : n • 𝟙 L = 0)
  (hp : letI := R.coefficientModule hL; Module.Projective (ZMod n) M)

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower
  WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

local instance _root_.WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower : IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
    (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL) :=
  WeilConjectures.CurveTrace.TensorHom.coeffTower (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) _

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) [Nonempty U.toScheme] {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hL : n • 𝟙 L = 0) (hn : (n : k) ≠ 0)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensor_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorModel c U R n hL hn) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_bounded c U R n hn _

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensor_finite (i : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorModel c U R n hL hn).X i) := by
  letI : Module (ZMod n) (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL) := WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffModule U R n hL
  letI : Finite (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL) := inferInstanceAs (Finite M)
  letI : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL) := Module.Finite.of_finite
  letI : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) := WeilConjectures.CurveTrace.FrameShriek.descendedRight_finite c U R n hn i
  letI : Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) := Module.Finite.of_finite
  change Module.Finite (ZMod n) (WeilConjectures.CurveTrace.Balanced.Tensor (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
    ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) (WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hL))
  infer_instance

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) := by
  refine ⟨{0, 1, 2}, fun i hi => ?_⟩
  exact ModuleCat.subsingleton_of_isZero (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support c U R n hn i (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    omega))

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) [Nonempty U.toScheme] {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hL : n • 𝟙 L = 0) (hn : (n : k) ≠ 0)
  (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.FrameShriek.nativeDescendedDerivedFrobenius_monodromy_tensor_square :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c ((WeilConjectures.Etale.shriek U.ι).obj L)) ≫
        (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorDerivedIso c U R n hL hn).hom =
      (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorDerivedIso c U R n hL hn).hom ≫ DerivedCategory.Q.map
        (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hL hn p)) := by
  let V := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)
  let e := WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorIso c U R n hL hn
  have ht : WeilConjectures.CurveTrace.FrameShriek.descendedTensorFrobenius c U R n hn (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hL) p ≫ e.hom =
      e.hom ≫ WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hL hn p := by
    change WeilConjectures.CurveTrace.FrameShriek.descendedTensorFrobenius c U R n hn (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hL) p ≫ e.hom =
      e.hom ≫ e.inv ≫ (WeilConjectures.CurveTrace.FrameShriek.descendedTensorFrobenius c U R n hn (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hL) p ≫ e.hom)
    exact (e.hom_inv_id_assoc _).symm
  have hq := congrArg (fun z => DerivedCategory.Q.map (V.map z)) ht
  simp only [Functor.map_comp] at hq
  simp only [WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorDerivedIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, WeilConjectures.CurveTrace.FrameShriek.nativeDescendedDerivedFrobenius_lcc_tensor_square,
    Category.assoc, hq, ← Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.nativeDescendedDerivedFrobenius_monodromy_tensor_pow (r : ℕ) :
    (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorDerivedIso c U R n hL hn).conj
      (DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c ((WeilConjectures.Etale.shriek U.ι).obj L)) ^ r)) =
    DerivedCategory.Q.map
      (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hL hn p) ^ r)) :=
  WeilConjectures.CurveTrace.mapped_end_conj_pow DerivedCategory.Plus.ι
    (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
    (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorDerivedIso c U R n hL hn)
    (WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c ((WeilConjectures.Etale.shriek U.ι).obj L))
    (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hL hn p)
    (WeilConjectures.CurveTrace.FrameShriek.nativeDescendedDerivedFrobenius_monodromy_tensor_square c U R n hL hn p) r

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.monodromyCoeffTower
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) [Nonempty U.toScheme]
  (L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme) (hL : FiniteFields.Etale.IsFiniteLocallyConstant L)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (hN : n • 𝟙 L = 0)
  (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

include hL in
set_option maxHeartbeats 800000 in
theorem _root_.solution :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M) (R : WeilConjectures.CurveTrace.FiniteFrameCover L M),
      WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorModel c U R n hN hn) ∧
      (∀ i, Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorModel c U R n hN hn).X i)) ∧
      WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) ∧
      (∀ i, Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i)) ∧
      (∀ i, Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
        ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i)) ∧
      ∀ r : ℕ, (WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorDerivedIso c U R n hN hn).conj
        (DerivedCategory.Plus.ι.map ((WeilConjectures.CurveTrace.nativeDescendedDerivedFrobenius p c ((WeilConjectures.Etale.shriek U.ι).obj L)) ^ r)) =
        DerivedCategory.Q.map
          (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensorFrobenius c U R n hN hn p) ^ r)) := by
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton c
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace c
  let : IsNoetherian X := ⟨⟩
  let : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact _)
  let : IsNoetherian U.toScheme := ⟨⟩
  let : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨M, hM, hf, ⟨R⟩⟩ := WeilConjectures.CurveTrace.exists_finiteFrameCover hL
  let := hM
  let := hf
  exact ⟨M, hM, hf, R, WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensor_bounded c U R n hN hn,
    WeilConjectures.CurveTrace.FrameShriek.descendedMonodromyTensor_finite c U R n hN hn,
    WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R n hn, WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn,
    WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn,
    WeilConjectures.CurveTrace.FrameShriek.nativeDescendedDerivedFrobenius_monodromy_tensor_pow c U R n hN hn p⟩

end WeilConjectures.CurveTrace

end

end
