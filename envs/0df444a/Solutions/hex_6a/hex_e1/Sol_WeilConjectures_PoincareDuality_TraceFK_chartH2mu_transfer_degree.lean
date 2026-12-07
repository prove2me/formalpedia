-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartH2mu_transfer_degree
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:39:04.408259+00:00
-- url     : https://prove2.me/submissions/93b7a3ec-562a-4235-800e-ab845aeb81ff

import Mathlib
import Definitions.hex_02.hex_f0.Def_WeilConjectures_Etale_CurveSystemsHeavy2
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_45.hex_2b.Def_WeilConjectures_PoincareDuality_TraceFKChartNormDivisorAssemblyHeavy
import Theorems.hex_48.hex_0d.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorComponent_order
import Theorems.hex_34.hex_a5.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorGenericMapOf_square
import Theorems.hex_ba.hex_bc.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorPush_components
import Theorems.hex_60.hex_05.Thm_WeilConjectures_PoincareDuality_TraceFK_chartKummerBoundary_transfer
import Theorems.hex_e7.hex_8b.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormDivisor_of_sections
import Theorems.hex_81.hex_b4.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormGeneric_unit_product
import Theorems.hex_92.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormPic_degree_of_divisorSquare
import Theorems.hex_3a.hex_94.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteExtensionOrder_mul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartH2mu_transfer_degree`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.liftCompInv WeilConjectures.PoincareDuality.TraceFK.liftCompInv_last WeilConjectures.PoincareDuality.TraceFK.liftCongr WeilConjectures.PoincareDuality.TraceFK.liftCongr_last from Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private liftCompInv liftCompInv_last liftCongr liftCongr_last from Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

@[reassoc] private theorem liftCompInv_last :
    (liftCompInv V v g).left ≫ pullback.snd V.hom (g ≫ v) =
        pullback.snd (pullback.snd V.hom v) g :=
  pullback.lift_snd _ _ _

@[reassoc] private theorem liftCongr_last {a b : X' ⟶ Y} (e : a = b) :
    (liftCongr V e).left ≫ pullback.snd V.hom a = pullback.snd V.hom b :=
  pullback.lift_snd _ _ _

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

open private WeilConjectures.PoincareDuality.TraceFK.chartFunctionField_data from Definitions.hex_0e.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale (genericMap)
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartFunctionField_data from Definitions.hex_0e.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f]

theorem chartFunctionFieldMap_finite [IsFinite f] :
    (chartFunctionFieldMap f).hom.Finite :=
  (chartFunctionField_data f).1

theorem chartGenericMap_finite [IsFinite f] : IsFinite (Spec.map (chartFunctionFieldMap f)) :=
  (IsFinite.SpecMap_iff _).mpr (chartFunctionFieldMap_finite f)

theorem chartGenericMap_flat : Flat (Spec.map (chartFunctionFieldMap f)) :=
  Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite IsDedekindDomain
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k]
  {X : Scheme.{0}} [IsIntegral X] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (d : ChartData X)

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

set_option backward.isDefEq.respectTransparency.types false in

theorem chartDivisorValue_order (l : (etalePt (kPts c)).obj d.obj)
    (s : ToType ((Gpush X).obj.obj (op d.obj))) :
    Cech.val ((divMap c).hom.app (op d.obj) s) l =
      finiteExtensionOrder (d.hos l) (Units.map d.ψ.toMonoidHom (Gm.unit _ s)) := by
  rw [divMap_val, divMapP_app]
  change d.ordAt l.1 (d.ψ (Gm.unit _ s).val) = _
  exact d.ordAt_eq l.1 (d.hos l) rfl _

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in
private def chartDivisorSum (V : Y.Etale)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj V) : ℤ := by
  let : Finite (FibPt f (y.1 ≫ V.hom)) := fibPt_finite
  exact ∑ᶠ t : FibPt f (y.1 ≫ V.hom), φ (chartDivisorPointLift f cX cY hf V y t)

include hf in
private theorem chartDivisorSum_naturality {V W : Y.Etale} (a : W ⟶ V)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj W) :
    chartDivisorSum f cX cY hf V φ ((etalePt (kPts cY)).map a y) =
      chartDivisorSum f cX cY hf W (φ ∘ (etalePt (kPts cX)).map ((smallEtaleBaseChange f).map a)) y := by
  let z := (etalePt (kPts cY)).map a y
  have h : z.1 ≫ V.hom = y.1 ≫ W.hom :=
    (Category.assoc _ _ _).trans (congrArg (y.1 ≫ ·) (MorphismProperty.Over.w a))
  let : Finite (FibPt f (z.1 ≫ V.hom)) := fibPt_finite
  let : Finite (FibPt f (y.1 ≫ W.hom)) := fibPt_finite
  let : Fintype (FibPt f (z.1 ≫ V.hom)) := Fintype.ofFinite _
  let : Fintype (FibPt f (y.1 ≫ W.hom)) := Fintype.ofFinite _
  let e : FibPt f (z.1 ≫ V.hom) ≃ FibPt f (y.1 ≫ W.hom) :=
    { toFun := fun t ↦ ⟨t.1, t.2.trans h⟩
      invFun := fun t ↦ ⟨t.1, t.2.trans h.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [chartDivisorSum, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e _ _ (fun t ↦
    congrArg φ (chartDivisorPointLift_naturality f cX cY hf a y (e t) t rfl).symm)

variable [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

omit [IsIntegral Y] [SmoothOfRelativeDimension 1 cY] in
include hf in
private theorem chartDivisorSum_mem (V : Y.Etale)
    (z : ToType ((Dq cX).obj.obj (op ((smallEtaleBaseChange f).obj V)))) :
    chartDivisorSum f cX cY hf V (Cech.val z) ∈ Cech.Dsub (etalePt (kPts cY)) (qcObj Y) V := by
  classical
  intro W a hW
  let W' := (smallEtaleBaseChange f).obj W
  let b := (smallEtaleBaseChange f).map a
  let p : W'.left ⟶ W.left := pullback.fst W.hom f
  have : CompactSpace W.left := hW
  have : IsFinite p := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback W.hom f).flip ‹IsFinite f›
  have hW' : W' ∈ qcObj X := QuasiCompact.compactSpace_of_compactSpace p
  let ψ := Cech.val z ∘ (etalePt (kPts cX)).map b
  have hψ : (Function.support ψ).Finite := z.down.2 W' b hW'
  refine (hψ.image (chartDivisorPointMap f cX cY hf W)).subset ?_
  intro y hy
  change chartDivisorSum f cX cY hf V (Cech.val z) ((etalePt (kPts cY)).map a y) ≠ 0 at hy
  rw [chartDivisorSum_naturality] at hy
  by_contra hn
  apply hy
  let : Finite (FibPt f (y.1 ≫ W.hom)) := fibPt_finite
  let : Fintype (FibPt f (y.1 ≫ W.hom)) := Fintype.ofFinite _
  rw [chartDivisorSum, finsum_eq_sum_of_fintype]
  apply Finset.sum_eq_zero
  intro t _
  by_contra ht
  exact hn ⟨chartDivisorPointLift f cX cY hf W y t, ht,
    chartDivisorPointLift_map f cX cY hf W y t⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (d : ChartData Y)
  (i : _root_.ConnectedComponents (chartDivisorCover f d).left)

local notation "DC" => chartDivisorCoverData f cX d i

variable [IsDominant f]

set_option backward.isDefEq.respectTransparency.types false in
theorem chartDivisorGenericMap_square :
    chartDivisorGenericMap f cX d i ≫ pullback.fst d.obj.hom (genericMap Y) =
      pullback.fst (DC).obj.hom (genericMap X) ≫ chartDivisorCoverMap f cX d i :=
  chartDivisorGenericMapOf_square (chartGenericMap_isPullback f) d.obj
    (D := (DC).obj) (chartDivisorCoverInclusion f cX d i)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open IsDedekindDomain WeilConjectures.Etale
open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem finiteExtensionOrder_prod {A K I : Type*} [CommRing A]
    [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) (s : Finset I) (x : I → Kˣ) :
    finiteExtensionOrder v (∏ i ∈ s, x i) = ∑ i ∈ s, finiteExtensionOrder v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finiteExtensionOrder]
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, finiteExtensionOrder_mul, ih]

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  [IsFinite (Spec.map (chartFunctionFieldMap f))] [Flat (Spec.map (chartFunctionFieldMap f))]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

set_option backward.isDefEq.respectTransparency.types false in
include hf in

theorem chartNormDivisor_sections (d : ChartData Y)
    (z : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op d.obj)))
    (y : (etalePt (kPts cY)).obj d.obj) :
    Cech.val ((chartDivisorPush f cX cY hf).hom.app (op d.obj)
      ((divMap cX).hom.app (op ((smallEtaleBaseChange f).obj d.obj)) z)) y =
    Cech.val ((divMap cY).hom.app (op d.obj) ((chartNormGeneric f).hom.app (op d.obj) z)) y := by
  let I := _root_.ConnectedComponents (chartDivisorCover f d).left
  let : Fintype I := Fintype.ofFinite _
  let D := fun i : I ↦ chartDivisorCoverData f cX d i
  let a := fun i : I ↦ chartDivisorCoverMap f cX d i
  let b := fun i : I ↦ chartDivisorGenericMap f cX d i
  let w := fun i : I ↦ (Gpush X).obj.map (chartDivisorCoverInclusion f cX d i).op z
  let x (i : I) : d.Lˣ :=
    let : Algebra d.L (D i).L := (chartFractionMap (D i) d (b i)).toAlgebra
    Units.map (Algebra.norm d.L) (Units.map (D i).ψ.toMonoidHom (Gm.unit _ (w i)))
  rw [chartDivisorValue_order, chartNormGeneric_unit_product f cX d z]
  have hp := chartDivisorPush_components f cX cY hf d y z
  refine hp.trans (?_ : _ = ∑ i : I, finiteExtensionOrder (d.hos y) (x i)) |>.trans
    (finiteExtensionOrder_prod (d.hos y) Finset.univ x).symm
  apply Finset.sum_congr rfl
  intro i _
  let e := chartDivisorCoverRationalFibreEquiv f cX cY hf d y i
  have hsum := finsum_comp_equiv e (f := fun l ↦
    Cech.val ((divMap cX).hom.app (op (D i).obj) (w i)) l.1)
  have hi : IsFinite (a i) := chartDivisorCoverMap_finite f cX d i
  have hi' : Flat (a i) := chartDivisorCoverMap_flat f cX d i
  have horder := @chartDivisorComponent_order k _ _ X Y _ _ cX _ cY _ (D i) d (a i)
    hi hi' (b i) (chartDivisorCoverMap_over f cX d i cY hf)
    (chartDivisorGenericMap_square f cX d i) y (w i)
  exact hsum.trans horder.symm

set_option backward.isDefEq.respectTransparency.types false in
include hf in

theorem chartNormDivisor :
    (smallEtalePushforward f).map (divMap cX) ≫ chartDivisorPush f cX cY hf =
      chartNormGeneric f ≫ divMap cY :=
  chartNormDivisor_of_sections f cX cY hf (chartNormDivisor_sections f cX cY hf)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f] [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k)) [IsProper cX] [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)

set_option backward.isDefEq.respectTransparency.types false in
include hf in

theorem chartNormPic_degree (z : @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg cX)) :
    let : Algebra k X.functionField := ffAlg cX
    let : Algebra k Y.functionField := ffAlg cY
    let : AlgebraicCurve.IsCurveOver k X.functionField := WeilConjectures.isCurveOver_functionField cX
    let : AlgebraicCurve.IsCurveOver k Y.functionField := WeilConjectures.isCurveOver_functionField cY
    WeilConjectures.Curve.picDeg k Y.functionField ((picEquivH1Gm cY).symm
      (Sheaf.H.map (chartNormGm f) 1
        ((HFiniteEquiv f (Gm X) 1).symm (picEquivH1Gm cX z)))) =
      WeilConjectures.Curve.picDeg k X.functionField z := by
  let : IsFinite (Spec.map (chartFunctionFieldMap f)) := chartGenericMap_finite f
  let : Flat (Spec.map (chartFunctionFieldMap f)) := chartGenericMap_flat f
  let a := chartDivisorSequenceMap f cX cY hf (chartNormDivisor f cX cY hf)
  exact chartNormPic_degree_of_divisorSquare f cX cY hf a rfl rfl z

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartH2mu_bdry_degree {Z : Scheme.{0}} [IsIntegral Z]
    (c : Z ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (z : (Gm Z).H 1) :
    let : Algebra k Z.functionField := ffAlg c
    let : AlgebraicCurve.IsCurveOver k Z.functionField := WeilConjectures.isCurveOver_functionField c
    HigherDirectImage.Curve.H2muEquivZMod c n hn (z.comp (Kummer.shortExact n (isUnit_natCast c n hn)).extClass rfl) =
      ((WeilConjectures.Curve.picDeg k Z.functionField ((picEquivH1Gm c).symm z) : ℤ) : ZMod n) := by
  let : Algebra k Z.functionField := ffAlg c
  let : AlgebraicCurve.IsCurveOver k Z.functionField := WeilConjectures.isCurveOver_functionField c
  obtain ⟨w, rfl⟩ := (picEquivH1Gm c).surjective z
  rw [AddEquiv.symm_apply_apply]
  change HigherDirectImage.Curve.H2muEquivZMod c n hn
    (bdry (Kummer.shortExact n (isUnit_natCast c n hn)) 1 (picEquivH1Gm c w)) = _
  rw [← picQuotEquivH2mu_mk c n hn w, HigherDirectImage.Curve.H2muEquivZMod, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]
  rfl

variable [LocallyOfFinitePresentation f]

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- The trace of curves is compatible with transfer on μ_n -/
theorem _root_.solution (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (z : (mu X n).H 2) :
    let m := flat f (betaMu f n)
    let : IsIso m := chartMuFlat_isIso f cY n hζ
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map ((finiteFlatTrace f).hom.app (mu Y n)) 2
        (Sheaf.H.map ((smallEtalePushforward f).map (inv m)) 2
          ((HFiniteEquiv f (mu X n) 2).symm z))) =
      HigherDirectImage.Curve.H2muEquivZMod cX n hn z := by
  intro m hm
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective ((picQuotEquivH2mu cX n hn).symm z)
  have hz : z = picQuotEquivH2mu cX n hn (QuotientAddGroup.mk w) :=
    ((picQuotEquivH2mu cX n hn).apply_symm_apply z).symm.trans (congrArg _ hw.symm)
  rw [hz, picQuotEquivH2mu_mk]
  change _ = HigherDirectImage.Curve.H2muEquivZMod cX n hn
    ((picEquivH1Gm cX w).comp (Kummer.shortExact n (isUnit_natCast cX n hn)).extClass rfl)
  have h := chartKummerBoundary_transfer f cY n hζ (isUnit_natCast cX n hn)
    (isUnit_natCast cY n hn) (picEquivH1Gm cX w)
  dsimp only at h
  refine (congrArg (HigherDirectImage.Curve.H2muEquivZMod cY n hn) h).trans ?_
  rw [chartH2mu_bdry_degree cY n hn, chartH2mu_bdry_degree cX n hn,
    AddEquiv.symm_apply_apply]
  exact congrArg (fun x : ℤ ↦ (x : ZMod n)) (chartNormPic_degree f cX cY hf w)

end WeilConjectures.PoincareDuality.TraceFK
end

end
