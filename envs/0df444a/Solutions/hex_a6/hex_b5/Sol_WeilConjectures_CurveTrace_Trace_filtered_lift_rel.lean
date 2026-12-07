-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.filtered_lift_rel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:33:11.927076+00:00
-- url     : https://prove2.me/submissions/e43d31f1-82ff-4bdf-9377-09afef35e074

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
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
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
import Theorems.hex_ff.hex_7c.Thm_WeilConjectures_CurveTrace_FiniteTorDevissage_exists_chainMap_of_derivedHom
import Theorems.hex_a2.hex_37.Thm_WeilConjectures_CurveTrace_Trace_cocone_cocycle_exact
import Theorems.hex_51.hex_2c.Thm_WeilConjectures_CurveTrace_Trace_homotopy_of_Q_map_eq
import Theorems.hex_72.hex_f3.Thm_WeilConjectures_CurveTrace_Trace_quasiIso_tau2_of_shortExact
import Theorems.hex_16.hex_79.Thm_WeilConjectures_CurveTrace_exists_isStrictlyLE_of_isBounded
set_option autoImplicit false

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

variable {C D : CochainComplex (ModuleCat R) ℤ}
  [∀ n, Module.Projective R (C.X n)] [∀ n, Module.Projective R (D.X n)]


lemma _root_.WeilConjectures.CurveTrace.isKProjective_of_isBounded (hC : WeilConjectures.CurveTrace.IsBounded C) : C.IsKProjective := by
  obtain ⟨d, hd⟩ := WeilConjectures.CurveTrace.exists_isStrictlyLE_of_isBounded hC
  have : C.IsStrictlyLE d := hd
  exact CochainComplex.isKProjective_of_projective C d

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.Trace

variable (n : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Cochains

open CochainComplex CochainComplex.HomComplex

end Cochains

open CochainComplex CochainComplex.HomComplex in
theorem _root_.solution (S T : ShortComplex (CochainComplex (ModuleCat.{1} (ZMod n)) ℤ))
    (hS : S.ShortExact) (hT : T.ShortExact)
    (pr₁ : ∀ q, Module.Projective (ZMod n) (T.X₁.X q))
    (pr₃ : ∀ q, Module.Projective (ZMod n) (T.X₃.X q))
    (b₁ : WeilConjectures.CurveTrace.IsBounded T.X₁) (b₃ : WeilConjectures.CurveTrace.IsBounded T.X₃) (q : T ⟶ S)
    (hq₁ : IsIso (DerivedCategory.Q.map q.τ₁)) (hq₃ : IsIso (DerivedCategory.Q.map q.τ₃))
    (Φ₀ : S ⟶ S) (ψ₁ : T.X₁ ⟶ T.X₁)
    (hψ₁ : DerivedCategory.Q.map (ψ₁ ≫ q.τ₁) = DerivedCategory.Q.map (q.τ₁ ≫ Φ₀.τ₁)) :
    ∃ (ψ₂ : T.X₂ ⟶ T.X₂) (_ : T.f ≫ ψ₂ = ψ₁ ≫ T.f) (h₂ : Homotopy (ψ₂ ≫ q.τ₂) (q.τ₂ ≫ Φ₀.τ₂)),
      ∀ i j, T.f.f i ≫ h₂.hom i j ≫ S.g.f j = 0 := by
  -- scindements degré par degré
  have hTi : ∀ i, (T.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)).ShortExact :=
    fun i => hT.map_of_exact _
  have sec : ∀ i, ∃ s : T.X₃.X i ⟶ T.X₂.X i, s ≫ T.g.f i = 𝟙 _ := fun i => by
    have : Module.Projective (ZMod n) (T.X₃.X i) := pr₃ i
    have hsurj : Function.Surjective (T.g.f i).hom :=
      (ModuleCat.epi_iff_surjective _).1 (hTi i).epi_g
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (T.g.f i).hom LinearMap.id hsurj
    exact ⟨ModuleCat.ofHom h, by ext x; simpa using LinearMap.congr_fun hh x⟩
  choose s hs using sec
  let σ : ∀ i, (T.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)).Splitting := fun i =>
    ShortComplex.Splitting.ofExactOfSection _ (hTi i).exact (s i) (hs i) (hTi i).mono_f
  let rr : ∀ i, T.X₂.X i ⟶ T.X₁.X i := fun i => (σ i).r
  let ss : ∀ i, T.X₃.X i ⟶ T.X₂.X i := fun i => (σ i).s
  have hid : ∀ i (x : T.X₂.X i), (T.f.f i).hom ((rr i).hom x) + (ss i).hom ((T.g.f i).hom x)
      = x := fun i x => by
    have e : rr i ≫ T.f.f i + T.g.f i ≫ ss i = 𝟙 (T.X₂.X i) := (σ i).id
    simpa using congrArg (fun φ => (ModuleCat.Hom.hom φ) x) e
  have hfr : ∀ i, T.f.f i ≫ rr i = 𝟙 _ := fun i => (σ i).f_r
  -- `T.X₂` borné projectif, `q₂` quasi-isomorphisme
  have pr₂ : ∀ i, Module.Projective (ZMod n) (T.X₂.X i) := fun i => by
    have : Module.Projective (ZMod n) (T.X₁.X i) := pr₁ i
    have : Module.Projective (ZMod n) (T.X₃.X i) := pr₃ i
    refine Module.Projective.of_split (LinearMap.prod (rr i).hom (T.g.f i).hom)
      ((T.f.f i).hom ∘ₗ LinearMap.fst _ _ _ + (ss i).hom ∘ₗ LinearMap.snd _ _ _) ?_
    ext x
    simpa using hid i x
  have b₂ : WeilConjectures.CurveTrace.IsBounded T.X₂ := by
    classical
    obtain ⟨A, hA⟩ := b₁
    obtain ⟨B, hB⟩ := b₃
    refine ⟨A ∪ B, fun i hi => ⟨fun x y => ?_⟩⟩
    simp only [Finset.mem_union, not_or] at hi
    have h1 := hA i hi.1
    have h3 := hB i hi.2
    rw [← hid i x, ← hid i y, Subsingleton.elim ((rr i).hom x) ((rr i).hom y),
      Subsingleton.elim ((T.g.f i).hom x) ((T.g.f i).hom y)]
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hq₁ hq₃
  have qi₂ : QuasiIso q.τ₂ := WeilConjectures.CurveTrace.Trace.quasiIso_tau2_of_shortExact q hT hS hq₁ hq₃
  have hq₂ : IsIso (DerivedCategory.Q.map q.τ₂) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; exact qi₂
  -- relèvement brut `ψ₂⁰` et homotopies
  have : ∀ i, Module.Projective (ZMod n) (T.X₂.X i) := pr₂
  obtain ⟨ψ₂₀, hψ₂₀⟩ := WeilConjectures.CurveTrace.FiniteTorDevissage.exists_chainMap_of_derivedHom b₂
    (DerivedCategory.Q.map q.τ₂ ≫ DerivedCategory.Q.map Φ₀.τ₂ ≫ inv (DerivedCategory.Q.map q.τ₂))
  have hψ₂₀' : DerivedCategory.Q.map (ψ₂₀ ≫ q.τ₂) = DerivedCategory.Q.map (q.τ₂ ≫ Φ₀.τ₂) := by
    simp only [Functor.map_comp, hψ₂₀, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨H₀⟩ := WeilConjectures.CurveTrace.Trace.homotopy_of_Q_map_eq n pr₂ b₂ _ _ hψ₂₀'
  obtain ⟨H₁⟩ := WeilConjectures.CurveTrace.Trace.homotopy_of_Q_map_eq n pr₁ b₁ _ _ hψ₁
  obtain ⟨z₀, hz₀⟩ := Cochain.equivHomotopy _ _ H₀
  obtain ⟨z₁, hz₁⟩ := Cochain.equivHomotopy _ _ H₁
  -- défaut sur `T.X₁`
  have c₁ : T.f ≫ q.τ₂ ≫ Φ₀.τ₂ = q.τ₁ ≫ Φ₀.τ₁ ≫ S.f := by
    rw [← reassoc_of% q.comm₁₂, Φ₀.comm₁₂]
  have c₂ : ψ₁ ≫ q.τ₁ ≫ S.f = ψ₁ ≫ T.f ≫ q.τ₂ := by rw [q.comm₁₂]
  let e : Cochain T.X₁ T.X₂ 0 := Cochain.ofHom (T.f ≫ ψ₂₀) - Cochain.ofHom (ψ₁ ≫ T.f)
  have he : δ 0 1 e = 0 := by simp [e]
  let ε : Cochain T.X₁ S.X₂ (-1) :=
    (Cochain.ofHom T.f).comp z₀ (zero_add _) - z₁.comp (Cochain.ofHom S.f) (add_zero _)
  have hδz₀ : δ (-1) 0 z₀ = Cochain.ofHom (ψ₂₀ ≫ q.τ₂) - Cochain.ofHom (q.τ₂ ≫ Φ₀.τ₂) := by
    rw [hz₀, add_sub_cancel_right]
  have hδz₁ : δ (-1) 0 z₁ = Cochain.ofHom (ψ₁ ≫ q.τ₁) - Cochain.ofHom (q.τ₁ ≫ Φ₀.τ₁) := by
    rw [hz₁, add_sub_cancel_right]
  have hε : δ (-1) 0 ε = e.comp (Cochain.ofHom q.τ₂) (add_zero 0) := by
    simp only [ε, e, δ_sub, δ_ofHom_comp, δ_comp_ofHom, hδz₀, hδz₁, Cochain.comp_sub,
      Cochain.sub_comp, ← Cochain.ofHom_comp, Category.assoc, c₁, c₂]
    abel
  have := WeilConjectures.CurveTrace.isKProjective_of_isBounded b₁
  obtain ⟨k, κ, hk, hκ⟩ := WeilConjectures.CurveTrace.Trace.cocone_cocycle_exact q.τ₂ e he ε hε
  -- correction par la rétraction
  let R : Cochain T.X₂ T.X₁ 0 := Cochain.ofHoms rr
  have hfR : (Cochain.ofHom T.f).comp R (zero_add 0) = Cochain.ofHom (𝟙 _) := by
    ext p x
    simpa [R] using congrArg (fun φ => (ModuleCat.Hom.hom φ) x) (hfr p)
  let Kc : Cochain T.X₂ T.X₂ (-1) := R.comp k (zero_add _)
  let Kκ : Cochain T.X₂ S.X₂ (-2) := R.comp κ (zero_add _)
  have hfK : (Cochain.ofHom T.f).comp Kc (zero_add _) = k := by
    simp only [Kc]
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain, hfR, Cochain.id_comp]
  have hfKκ : (Cochain.ofHom T.f).comp Kκ (zero_add _) = κ := by
    simp only [Kκ]
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain, hfR, Cochain.id_comp]
  let D : T.X₂ ⟶ T.X₂ :=
    Cocycle.homOf (Cocycle.mk (δ (-1) 0 Kc) 1 (zero_add 1) (δ_δ _ _ _ _))
  have hD : Cochain.ofHom D = δ (-1) 0 Kc := Cocycle.cochain_ofHom_homOf_eq_coe _
  refine ⟨ψ₂₀ - D, ?_, ?_⟩
  · apply Cochain.ofHom_injective
    rw [Cochain.ofHom_comp, Cochain.ofHom_sub, Cochain.comp_sub, hD, ← δ_ofHom_comp, hfK, hk]
    simp only [e, ← Cochain.ofHom_comp]
    abel
  let z₂ : Cochain T.X₂ S.X₂ (-1) :=
    z₀ - Kc.comp (Cochain.ofHom q.τ₂) (add_zero _) + δ (-2) (-1) Kκ
  have hz₂ : Cochain.ofHom ((ψ₂₀ - D) ≫ q.τ₂) = δ (-1) 0 z₂ + Cochain.ofHom (q.τ₂ ≫ Φ₀.τ₂) := by
    rw [Preadditive.sub_comp, Cochain.ofHom_sub, hz₀, Cochain.ofHom_comp D, hD]
    simp only [z₂, δ_add, δ_sub, δ_δ, δ_comp_ofHom, add_zero]
    abel
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨z₂, hz₂⟩, fun i j => ?_⟩
  have hres : ((Cochain.ofHom T.f).comp z₂ (zero_add _)).comp (Cochain.ofHom S.g) (add_zero _)
      = 0 := by
    have h1 : (Cochain.ofHom T.f).comp (Kc.comp (Cochain.ofHom q.τ₂) (add_zero _)) (zero_add _) =
        k.comp (Cochain.ofHom q.τ₂) (add_zero _) := by
      rw [← Cochain.comp_assoc_of_first_is_zero_cochain, hfK]
    have h2 : (Cochain.ofHom T.f).comp (δ (-2) (-1) Kκ) (zero_add _) =
        k.comp (Cochain.ofHom q.τ₂) (add_zero _) - ε := by
      rw [← δ_ofHom_comp, hfKκ, hκ]
    have h3 : (Cochain.ofHom T.f).comp z₂ (zero_add _) = z₁.comp (Cochain.ofHom S.f) (add_zero _) := by
      simp only [z₂, Cochain.comp_add, Cochain.comp_sub, h1, h2, ε]
      abel
    rw [h3, Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, S.zero,
      Cochain.ofHom_zero, Cochain.comp_zero]
  by_cases hij : i + (-1) = j
  · have := Cochain.congr_v hres i j hij
    simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
      Cochain.zero_v, Category.assoc] at this
    simpa [Cochain.equivHomotopy, hij] using this
  · simp [Cochain.equivHomotopy, hij]

end WeilConjectures.CurveTrace.Trace

end

end
