-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_components
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:40.329493+00:00
-- url     : https://prove2.me/submissions/c04a8b0a-2224-48f0-b312-ca51b47b89cf

import Mathlib
import Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_components`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

open private WeilConjectures.PoincareDuality.TraceFK.chartIndex from Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartIndex from Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  (d : ChartData Y)
  (y : (etalePt (kPts cY)).obj d.obj)

local notation "I" => chartIndex f d

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- Pushforward of divisors through the components -/
theorem _root_.solution
    (s : ToType ((Gpush X).obj.obj (op (chartDivisorCover f d)))) :
    let : Fintype I := Fintype.ofFinite _
    Cech.val ((chartDivisorPush f cX cY hf).hom.app (op d.obj)
      ((divMap cX).hom.app (op (chartDivisorCover f d)) s)) y =
      ∑ i : I, ∑ᶠ t : FibPt (chartDivisorCoverMap f cX d i) y.1,
        Cech.val ((divMap cX).hom.app (op (chartDivisorCoverData f cX d i).obj)
          ((Gpush X).obj.map (chartDivisorCoverInclusion f cX d i).op s))
          (chartDivisorCoverRationalFibreEquiv f cX cY hf d y i t).1 := by
  intro F
  let W := chartDivisorCover f d
  let p := chartDivisorProjection f d
  let h := (IsPullback.of_hasPullback d.obj.hom f).flip
  let e := chartDivisorCoverFibreEquiv f cX d y.1
  let E := e.trans (fibPtEquiv h y.1)
  let z := (divMap cX).hom.app (op W) s
  let T : FibPt f (y.1 ≫ d.obj.hom) → ℤ := fun t ↦
    Cech.val z (chartDivisorPointLift f cX cY hf d.obj y t)
  let A := fun i : I ↦ FibPt (chartDivisorCoverMap f cX d i) y.1
  let H (i : I) (t : A i) : ℤ :=
    Cech.val ((divMap cX).hom.app (op (chartDivisorCoverData f cX d i).obj)
      ((Gpush X).obj.map (chartDivisorCoverInclusion f cX d i).op s))
      (chartDivisorCoverRationalFibreEquiv f cX cY hf d y i t).1
  have hT (i : I) (t : A i) : T (E ⟨i, t⟩) = H i t := by
    let a := chartDivisorCoverInclusion f cX d i
    let l := (chartDivisorCoverRationalFibreEquiv f cX cY hf d y i t).1
    have hl : chartDivisorPointLift f cX cY hf d.obj y (E ⟨i, t⟩) =
        (etalePt (kPts cX)).map a l := by
      apply Subtype.ext
      apply pullback.hom_ext
      · exact (fibLift_fst f _ _ rfl _).trans t.2.symm
      · exact fibLift_snd f _ _ rfl _
    have hnat := congrFun (divMapP_naturality cX a s) l
    have heq := congrArg (Cech.val z) hl
    exact heq.trans hnat.symm
  have hcomp : (∑ᶠ t : FibPt f (y.1 ≫ d.obj.hom), T t) =
      ∑ᶠ u : Sigma A, H u.1 u.2 :=
    finsum_eq_of_bijective E E.bijective (fun u ↦ (hT u.1 u.2).symm) |>.symm
  letI (i : I) : Finite (A i) := fibPt_finite
  letI (i : I) : Fintype (A i) := Fintype.ofFinite _
  change (∑ᶠ t : FibPt f (y.1 ≫ d.obj.hom), T t) = ∑ i : I, ∑ᶠ t : A i, H i t
  rw [hcomp]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

end WeilConjectures.PoincareDuality.TraceFK
end

end
