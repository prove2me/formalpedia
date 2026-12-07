-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv_germ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:12:49.008569+00:00
-- url     : https://prove2.me/submissions/8c7e6c40-bf94-4d11-bd40-8ec8b072e0c5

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
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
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
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
import Definitions.hex_75.hex_aa.Def_WeilConjectures_CurveTrace_PerfectNativeGlobalSectionsEvaluation
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_8d.hex_3d.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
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
import Theorems.hex_b2.hex_d0.Thm_WeilConjectures_CurveTrace_globalSectionsGerm_eq_native
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite AddCommGrpCat

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X)

theorem _root_.WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv_apply
    (x : ToType (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.obj F)) :
    WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv F x =
      ((constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv
        (AddCommGrpCat.of (ULift.{1} ℤ)) F x) (ULift.up 1) := by rfl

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

private theorem homEquiv_leftAdjointUniq_hom_comp
    {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R)
    {A : C} {B : D} (x : L'.obj A ⟶ B) :
    a.homEquiv A B ((a.leftAdjointUniq b).hom.app A ≫ x) = b.homEquiv A B x := by
  rw [a.homEquiv_naturality_right, a.homEquiv_leftAdjointUniq_hom_app, b.homEquiv_unit]

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  (A : Ab.{1}) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (x : WeilConjectures.Etale.const X A ⟶ F)

theorem _root_.WeilConjectures.CurveTrace.pushforward_constant_homEquiv :
    (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).homEquiv A
      ((FiniteFields.Etale.smallEtalePushforward f).obj F)
      ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction f).homEquiv _ F ((WeilConjectures.Etale.constIso f A).hom ≫ x)) =
    (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homEquiv A F x ≫
      (FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso f).inv.app F := by
  let a := ((constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).comp
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction f)).ofNatIsoRight
      (FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso f)
  let b := constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal
  apply (cancel_mono ((FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso f).hom.app F)).1
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h := homEquiv_leftAdjointUniq_hom_comp a b x
  dsimp only [a, b] at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  convert h using 1 <;> rfl

theorem _root_.WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso_apply
    (x : ToType (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.obj F)) :
    (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso f F).hom x =
      (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction f).homEquiv _ F
        ((WeilConjectures.Etale.constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫ x) := by rfl

theorem _root_.WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv_pushforward
    (x : ToType (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.obj F)) :
    WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv ((FiniteFields.Etale.smallEtalePushforward f).obj F) ((WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso f F).hom x) =
    F.obj.map (PreservesTerminal.iso (FiniteFields.Etale.smallEtaleBaseChange f)).hom.op
      (WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv F x) := by
  have h := ConcreteCategory.congr_hom
    (WeilConjectures.CurveTrace.pushforward_constant_homEquiv f (AddCommGrpCat.of (ULift.{1} ℤ)) F x) (ULift.up 1)
  rw [WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv_apply, WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso_apply, WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv_apply]
  simp only [FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso, NatIso.ofComponents_inv_app,
    Functor.mapIso_inv, Iso.symm_inv, Iso.op_inv, ConcreteCategory.comp_apply] at h
  convert h using 1 <;> rfl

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

variable (K : Type) [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (x : ToType (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.obj F))
  (t : WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K))))

theorem _root_.solution :
    WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv K g F x t = WeilConjectures.CurveTrace.globalSectionsGerm t.val F x := by
  have hself : WeilConjectures.CurveTrace.finitePointGlobalSectionsEquiv K g F x t =
      WeilConjectures.Etale.stalkMap g (𝟙 (Spec (.of K))) F t
        (WeilConjectures.CurveTrace.globalSectionsGerm (𝟙 (Spec (.of K))) ((FiniteFields.Etale.smallEtalePushforward g).obj F)
          ((WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso g F).hom x)) := by rfl
  rw [hself, WeilConjectures.CurveTrace.globalSectionsGerm_eq_native, WeilConjectures.CurveTrace.globalSectionsGerm_eq_native]
  let Φ := Scheme.pointSmallEtale t.val
  let e := PreservesTerminal.iso (FiniteFields.Etale.smallEtaleBaseChange g)
  letI := Φ.uniqueFiberObj (⊤_ FiniteFields.Etale.SmallEtaleSite Z) terminalIsTerminal
  have hx : Φ.fiber.map e.hom
      (WeilConjectures.Etale.liftPt g (𝟙 (Spec (.of K))) t (WeilConjectures.CurveTrace.nativeTerminalPoint (𝟙 (Spec (.of K))))) =
      WeilConjectures.CurveTrace.nativeTerminalPoint t.val := Subsingleton.elim _ _
  change WeilConjectures.Etale.stalkMap g (𝟙 (Spec (.of K))) F t
    ((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).toPresheafFiber _ (WeilConjectures.CurveTrace.nativeTerminalPoint (𝟙 (Spec (.of K))))
      ((FiniteFields.Etale.smallEtalePushforward g).obj F).obj
      (WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv ((FiniteFields.Etale.smallEtalePushforward g).obj F) ((WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso g F).hom x))) = _
  rw [WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv_pushforward]
  have h₁ := ConcreteCategory.congr_hom
    (WeilConjectures.Etale.toPresheafFiber_stalkMap g (𝟙 (Spec (.of K))) F t
      (⊤_ FiniteFields.Etale.SmallEtaleSite (Spec (.of K))) (WeilConjectures.CurveTrace.nativeTerminalPoint (𝟙 (Spec (.of K)))))
    (F.obj.map e.hom.op (WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv F x))
  have h₂ := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_w e.hom
      (WeilConjectures.Etale.liftPt g (𝟙 (Spec (.of K))) t (WeilConjectures.CurveTrace.nativeTerminalPoint (𝟙 (Spec (.of K))))) F.obj)
    (WeilConjectures.CurveTrace.nativeGlobalSectionsEquiv F x)
  rw [hx] at h₂
  exact h₁.trans h₂

end WeilConjectures.CurveTrace

end

end
