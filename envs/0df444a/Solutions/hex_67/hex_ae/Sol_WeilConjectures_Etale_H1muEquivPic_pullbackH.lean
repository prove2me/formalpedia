-- Prove2me | solution 1 for WeilConjectures.Etale.H1muEquivPic_pullbackH
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:58:37.295483+00:00
-- url     : https://prove2.me/submissions/f540d8fa-a2a2-4489-8366-282f95c7bb96

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_7c.hex_20.Def_FiniteFields_Etale_ConstantPullbackComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_a0.hex_df.Def_WeilConjectures_Etale_CurveH1SystemHeavy
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_df.hex_b4.Thm_WeilConjectures_Etale_pullback_picEquivH1Gm
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

include hgc in

theorem _root_.WeilConjectures.Etale.H_map_phi_pullbackH (i : ℕ) (x : (WeilConjectures.Etale.constZN Y N).H i) :
    Sheaf.H.map (WeilConjectures.Etale.phi c' N hζ') i (WeilConjectures.Etale.pullbackH g (WeilConjectures.Etale.ZN N) i x) =
      WeilConjectures.Etale.pullbackCoeff g (WeilConjectures.Etale.betaMu g N) i (Sheaf.H.map (WeilConjectures.Etale.phi c N hζ) i x) := by
  rw [WeilConjectures.Etale.pullbackH_eq_coeff]
  exact (WeilConjectures.Etale.pullbackCoeff_naturality g (WeilConjectures.Etale.phi c N hζ) (WeilConjectures.Etale.phi c' N hζ') (WeilConjectures.Etale.betaConst g (WeilConjectures.Etale.ZN N)) (WeilConjectures.Etale.betaMu g N)
    (WeilConjectures.Etale.phi_betaMu g c c' ρ hgc N hζ hζ') i x).symm


theorem _root_.WeilConjectures.Etale.H_map_ι_pullbackCoeff (n i : ℕ) (x : (WeilConjectures.Etale.mu Y n).H i) :
    Sheaf.H.map (kernel.ι (n • 𝟙 (WeilConjectures.Etale.Gm Y'))) i (WeilConjectures.Etale.pullbackCoeff g (WeilConjectures.Etale.betaMu g n) i x) =
      WeilConjectures.Etale.pullbackCoeff g (WeilConjectures.Etale.betaGm g) i (Sheaf.H.map (kernel.ι (n • 𝟙 (WeilConjectures.Etale.Gm Y))) i x) :=
  (WeilConjectures.Etale.pullbackCoeff_naturality g _ _ (WeilConjectures.Etale.betaMu g n) (WeilConjectures.Etale.betaGm g) (WeilConjectures.Etale.betaMu_ι g n).symm i x).symm

end WeilConjectures.Etale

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

end Twist

section General

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
  {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))
  [IsAlgClosed K] [IsAlgClosed K'] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c']
  [IsProper c] [IsProper c'] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) (hn' : (n : K') ≠ 0)

include hθc in
theorem _root_.solution {ζ : K} {ζ' : K'} (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n)
    (hρ : ρ ζ = ζ') (x : (WeilConjectures.Etale.constZN Y n).H 1) :
    letI := WeilConjectures.Etale.ffAlg c
    letI := WeilConjectures.Etale.ffAlg c'
    (WeilConjectures.Etale.H1muEquivPic c' n hn' (Sheaf.H.map (WeilConjectures.Etale.phi c' n hζ') 1 (WeilConjectures.Etale.pullbackH θ (WeilConjectures.Etale.ZN n) 1 x)) :
        AlgebraicCurve.Pic K' Y'.functionField) =
      WeilConjectures.Curve.picTransport ρ (WeilConjectures.Etale.psiFF θ) (WeilConjectures.Etale.psiFF_base θ c c' ρ hθc)
        (WeilConjectures.Etale.H1muEquivPic c n hn (Sheaf.H.map (WeilConjectures.Etale.phi c n hζ) 1 x)) := by
  subst hρ
  let := WeilConjectures.Etale.ffAlg c
  let := WeilConjectures.Etale.ffAlg c'
  have := WeilConjectures.Etale.compactSpace_of_isProper c
  have := WeilConjectures.Etale.compactSpace_of_isProper c'
  rw [WeilConjectures.Etale.coe_H1muEquivPic, WeilConjectures.Etale.coe_H1muEquivPic,
    show Sheaf.H.map (WeilConjectures.Etale.phi c' n hζ') 1 (WeilConjectures.Etale.pullbackH θ (WeilConjectures.Etale.ZN n) 1 x) = _ from
      WeilConjectures.Etale.H_map_phi_pullbackH θ c c' ρ.toRingHom hθc n hζ hζ' 1 x, WeilConjectures.Etale.H_map_ι_pullbackCoeff]
  set y := Sheaf.H.map (kernel.ι (n • 𝟙 (WeilConjectures.Etale.Gm Y))) 1 (Sheaf.H.map (WeilConjectures.Etale.phi c n hζ) 1 x)
  have h := WeilConjectures.Etale.pullback_picEquivH1Gm θ c c' ρ hθc ((WeilConjectures.Etale.picEquivH1Gm c).symm y)
  rw [AddEquiv.apply_symm_apply] at h
  rw [h, AddEquiv.symm_apply_apply]

end General

section Geom

end Geom

end WeilConjectures.Etale

end

end
