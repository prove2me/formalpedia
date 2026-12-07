-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finitePointConstantPullbackTrace_fixed_count
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:11:38.334255+00:00
-- url     : https://prove2.me/submissions/b1d9e108-6537-4e4a-92e6-5283a3c333c5

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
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
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_f0.hex_2e.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantTraceCount
import Definitions.hex_57.hex_78.Def_WeilConjectures_CurveTrace_PerfectFinitePointDirectSumOperator
import Definitions.hex_e6.hex_3e.Def_WeilConjectures_CurveTrace_PerfectFinitePointFixedStalk
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_62.hex_94.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy1
import Definitions.hex_78.hex_df.Def_WeilConjectures_CurveTrace_PerfectFinitePointModulesHeavy2
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_68.hex_f3.Def_WeilConjectures_CurveTrace_PerfectFinitePointSectionTrace
import Definitions.hex_0a.hex_dc.Def_WeilConjectures_CurveTrace_PerfectFinitePointSectionsProjective
import Definitions.hex_b3.hex_9d.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearModules
import Definitions.hex_2f.hex_66.Def_WeilConjectures_CurveTrace_PerfectFinitePointSemilinearSections
import Definitions.hex_bb.hex_ce.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_8d.hex_3d.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
import Definitions.hex_ee.hex_b1.Def_WeilConjectures_CurveTrace_PerfectPointReparametrization
import Definitions.hex_c9.hex_ba.Def_WeilConjectures_CurveTrace_PerfectPullbackGroupFibres
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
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
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_08.hex_31.Thm_WeilConjectures_CurveTrace_finitePointDirectSumPullback_diagonal_zero
import Theorems.hex_61.hex_c9.Thm_WeilConjectures_CurveTrace_finitePointGlobalSectionsEquiv_germ
import Theorems.hex_9a.hex_ca.Thm_WeilConjectures_CurveTrace_globalSectionsGerm_pullback
import Theorems.hex_56.hex_54.Thm_WeilConjectures_CurveTrace_hsTrace_eq_sum_diagonal_blocks
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.constantTraceCountDecidableEq
attribute [local instance] WeilConjectures.CurveTrace.constantTraceCountFintype
attribute [local instance] WeilConjectures.CurveTrace.fibre_additive
attribute [local instance] WeilConjectures.CurveTrace.finitePointFixedStalkDecidableEq
attribute [local instance] WeilConjectures.CurveTrace.finitePointOperatorDecidableEq
attribute [local instance] WeilConjectures.CurveTrace.finitePointTraceDecidableEq
attribute [local instance] WeilConjectures.CurveTrace.finitePointTraceFintype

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

theorem _root_.WeilConjectures.CurveTrace.hsTrace_directSum_fixed [DecidableEq ι] (σ : ι → ι)
    (b : (⨁ i, P i) →ₗ[R] (⨁ i, P i))
    (hzero : ∀ i, σ i ≠ i →
      ((DirectSum.component R ι P i).comp b).comp (DirectSum.lof R ι P i) = 0) :
    WeilConjectures.CurveTrace.hsTrace b = ∑ i ∈ Finset.univ.filter (fun i => σ i = i),
      WeilConjectures.CurveTrace.hsTrace (((DirectSum.component R ι P i).comp b).comp (DirectSum.lof R ι P i)) := by
  rw [WeilConjectures.CurveTrace.hsTrace_directSum]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have h : σ i ≠ i := by
    intro hfix
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩)
  rw [hzero i h, WeilConjectures.CurveTrace.hsTrace_zero]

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

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Z ≅ Z)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) (hF : n • 𝟙 F = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ⟶ F)
  (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)

theorem _root_.WeilConjectures.CurveTrace.finitePointDirectSumPullback_diagonal_fixed
    (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) (ht : WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t) :
    ((DirectSum.component (ZMod n) _ (fun s => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF s : Type 1)) t).comp
      (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hF a)).comp
      (DirectSum.lof (ZMod n) _ (fun s => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF s : Type 1)) t) =
    WeilConjectures.CurveTrace.finitePointFixedStalkEnd g f F n hF a β hf t ht := by
  ext x
  change (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hF a
    (DirectSum.lof (ZMod n) _ (fun s => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF s : Type 1)) t x)) t = _
  rw [WeilConjectures.CurveTrace.finitePointDirectSumPullback_coordinates g f F n hF a β hf]
  exact congrArg (WeilConjectures.CurveTrace.finitePointSemilinearStalkLinear g f β hf F F n hF hF a t)
    (WeilConjectures.CurveTrace.directSum_lof_component_cast (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF)
      (WeilConjectures.CurveTrace.finitePointPermutation g f β hf t) t ht x)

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
  (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)

variable [∀ t : (WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K)))), Module.Finite (ZMod n) ((fun t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K))) => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t : Type 1)) t)] [∀ t : (WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K)))), Module.Projective (ZMod n) ((fun t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K))) => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t : Type 1)) t)]

theorem _root_.WeilConjectures.CurveTrace.hsTrace_finitePointSectionPullback :
    letI := WeilConjectures.CurveTrace.finitePointSections_moduleFinite g F n hF
    letI := WeilConjectures.CurveTrace.finitePointSections_moduleProjective g F n hF
    WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hF hF a) =
      ∑ t ∈ Finset.univ.filter (fun t => WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t),
        WeilConjectures.CurveTrace.hsTrace (((DirectSum.component (ZMod n) (WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K)))) (fun t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K))) => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t : Type 1)) t).comp
          (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hF a)).comp (DirectSum.lof (ZMod n) (WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K)))) (fun t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K))) => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t : Type 1)) t)) := by
  letI := WeilConjectures.CurveTrace.finitePointSections_moduleFinite g F n hF
  letI := WeilConjectures.CurveTrace.finitePointSections_moduleProjective g F n hF
  calc
    _ = WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hF a) :=
      (WeilConjectures.CurveTrace.hsTrace_conj (WeilConjectures.CurveTrace.finitePointSectionsDirectSumEquiv K g F n hF)
        (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hF hF a)).symm
    _ = _ := WeilConjectures.CurveTrace.hsTrace_directSum_fixed (fun t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K))) => (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t : Type 1)) (WeilConjectures.CurveTrace.finitePointPermutation g f β hf)
      (WeilConjectures.CurveTrace.finitePointDirectSumPullback g f F n hF a)
      (WeilConjectures.CurveTrace.finitePointDirectSumPullback_diagonal_zero g f F n hF a β hf)

theorem _root_.WeilConjectures.CurveTrace.hsTrace_finitePointSectionPullback_stalks :
    letI := WeilConjectures.CurveTrace.finitePointSections_moduleFinite g F n hF
    letI := WeilConjectures.CurveTrace.finitePointSections_moduleProjective g F n hF
    WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hF hF a) =
      ∑ t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (CommRingCat.of K))),
        if ht : WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t then
          WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointFixedStalkEnd g f F n hF a β hf t ht) else 0 := by
  letI := WeilConjectures.CurveTrace.finitePointSections_moduleFinite g F n hF
  letI := WeilConjectures.CurveTrace.finitePointSections_moduleProjective g F n hF
  rw [WeilConjectures.CurveTrace.hsTrace_finitePointSectionPullback g f F n hF a β hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t
  · rw [if_pos ht, dif_pos ht, WeilConjectures.CurveTrace.finitePointDirectSumPullback_diagonal_fixed g f F n hF a β hf t ht]
  · rw [if_neg ht, dif_neg ht]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

theorem _root_.WeilConjectures.CurveTrace.hsTrace_id_equiv (e : M ≃ₗ[R] N) :
    WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[R] M) = WeilConjectures.CurveTrace.hsTrace (LinearMap.id : N →ₗ[R] N) := by
  calc
    _ = WeilConjectures.CurveTrace.hsTrace ((e.toLinearMap.comp LinearMap.id).comp e.symm.toLinearMap) :=
      (WeilConjectures.CurveTrace.hsTrace_conj e LinearMap.id).symm
    _ = _ := congrArg WeilConjectures.CurveTrace.hsTrace (by ext x; exact e.apply_symm_apply x)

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
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Z ≅ Z) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hF : n • 𝟙 F = 0) (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]
  (j : F ≅ WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ⟶ F)

variable (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)
  (hfixed : ∀ (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) (ht : WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t),
    WeilConjectures.CurveTrace.finitePointFixedStalkEnd g f F n hF a β hf t ht = LinearMap.id)

include hfixed in
theorem _root_.solution :
    WeilConjectures.CurveTrace.finitePointConstantPullbackTrace g f F n hF M j a =
      Nat.card (Function.fixedPoints (WeilConjectures.CurveTrace.finitePointPermutation g f β hf)) •
        WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[ZMod n] M) := by
  classical
  letI (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) : Module.Finite (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t) :=
    WeilConjectures.CurveTrace.finitePointConstantFibre_moduleFinite g F n hF M j t
  letI (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) : Module.Projective (ZMod n) (WeilConjectures.CurveTrace.finitePointFibreModule K g F n hF t) :=
    WeilConjectures.CurveTrace.finitePointConstantFibre_moduleProjective g F n hF M j t
  letI := WeilConjectures.CurveTrace.finitePointSections_moduleFinite g F n hF
  letI := WeilConjectures.CurveTrace.finitePointSections_moduleProjective g F n hF
  change WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointSectionPullbackLinear f F F n hF hF a) = _
  calc
    _ = ∑ t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))),
        if ht : WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t then
          WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.finitePointFixedStalkEnd g f F n hF a β hf t ht) else 0 :=
      WeilConjectures.CurveTrace.hsTrace_finitePointSectionPullback_stalks g f F n hF a β hf
    _ = ∑ t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))),
        if WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t then WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[ZMod n] M) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t
      · rw [dif_pos ht, if_pos ht]
        exact (congrArg WeilConjectures.CurveTrace.hsTrace (hfixed t ht)).trans
          (WeilConjectures.CurveTrace.hsTrace_id_equiv (WeilConjectures.CurveTrace.finitePointConstantFibreLinearEquiv g F n hF M j t))
      · rw [dif_neg ht, if_neg ht]
    _ = (Finset.univ.filter (fun t => WeilConjectures.CurveTrace.finitePointPermutation g f β hf t = t)).card •
        WeilConjectures.CurveTrace.hsTrace (LinearMap.id : M →ₗ[ZMod n] M) := by rw [← Finset.sum_filter]; simp
    _ = _ := by
      congr 1
      simp only [Nat.card_eq_fintype_card, Function.fixedPoints, Fintype.card_subtype]
      rfl

end WeilConjectures.CurveTrace

end

end
