-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNormPic_degree_of_divisorSquare
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:19.632775+00:00
-- url     : https://prove2.me/submissions/47d0bfa3-5a0b-408f-8296-e9e117002354

import Mathlib
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_ae.hex_b5.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGm
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff
import Theorems.hex_f7.hex_bd.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorGlobalPush_degree
import Theorems.hex_13.hex_94.Thm_WeilConjectures_PoincareDuality_TraceFK_chartFinite_bdry_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNormPic_degree_of_divisorSquare`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

variable {K K' : Type}
  [Field K]
  [Field K']
  (c : Y ⟶ Spec (.of K))
  (c' : Y' ⟶ Spec (.of K'))

variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

variable [IsAlgClosed K] [IsAlgClosed K'] [IsProper c] [IsProper c'] [CompactSpace Y]
  [CompactSpace Y']

lemma picEquivH1Gm_mk (D : @AlgebraicCurve.Divisor K Y.functionField _ _ (ffAlg c)) :
    letI := ffAlg c
    picEquivH1Gm c (QuotientAddGroup.mk D) =
      boundary (divSeq_shortExact c) (termIsTerminal Y) ((divisorEquiv c).symm D) :=
  rfl

end WeilConjectures.Etale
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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

theorem chartHFinite_sections (G : SmallEtaleAbelianSheaf X)
    (w : ((smallEtalePushforward f).obj G).H 0) :
    Sheaf.H.equiv₀ G (termIsTerminal X) (HFiniteEquiv f G 0 w) =
      G.obj.map ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal X)).inv.op
        (Sheaf.H.equiv₀ ((smallEtalePushforward f).obj G) (termIsTerminal Y) w) := by
  let H := (smallEtalePushforward f).obj G
  let u := ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal X)).inv
  have hf : flat f (𝟙 H) = (adjG f).counit.app G :=
    (adjG f).homEquiv_symm_id G
  have he : HFiniteEquiv f G 0 w = pullbackCoeff f (𝟙 H) 0 w := by
    change HFinite f G 0 w = _
    simp only [HFinite, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, extAdj_apply,
      pullbackCoeff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hf]
  refine (congrArg (Sheaf.H.equiv₀ G (termIsTerminal X)) he).trans ?_
  exact WeilConjectures.Etale.equivZero_pullbackCoeff f (𝟙 H) (termIsTerminal Y) (termIsTerminal X) u w

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX] [SmoothOfRelativeDimension 1 cY]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in
include hf in

theorem chartDivisorBoundary_push
    (a : (divSeq cX).map (smallEtalePushforward f) ⟶ divSeq cY)
    (ha : a.τ₃ = chartDivisorPush f cX cY hf)
    (z : ToType ((Dq cX).obj.obj (op (termObj X)))) :
    Sheaf.H.map a.τ₁ 1 ((HFiniteEquiv f (Gm X) 1).symm
      (boundary (divSeq_shortExact cX) (termIsTerminal X) z)) =
    boundary (divSeq_shortExact cY) (termIsTerminal Y) (chartDivisorGlobalPush f cX cY hf z) := by
  let p := smallEtalePushforward f
  let G := Dq cX
  let H := (p.obj G)
  let e := (bcTopIsTerminal f).uniqueUpToIso (termIsTerminal X)
  let d := (Sheaf.H.equiv₀ G (termIsTerminal X)).symm z
  let w := (HFiniteEquiv f G 0).symm d
  let E := (G.obj.mapIso e.symm.op).addCommGroupIsoToAddEquiv
  have he := chartHFinite_sections f G w
  change (Sheaf.H.equiv₀ G (termIsTerminal X)) ((HFiniteEquiv f G 0) w) =
    E (Sheaf.H.equiv₀ H (termIsTerminal Y) w) at he
  rw [show HFiniteEquiv f G 0 w = d from AddEquiv.apply_symm_apply _ _,
    show Sheaf.H.equiv₀ G (termIsTerminal X) d = z from AddEquiv.apply_symm_apply _ _] at he
  have hw : Sheaf.H.equiv₀ H (termIsTerminal Y) w = E.symm z :=
    (E.symm_apply_eq.mpr he).symm
  have h₀ : Sheaf.H.equiv₀ (Dq cY) (termIsTerminal Y) (Sheaf.H.map a.τ₃ 0 w) =
      chartDivisorGlobalPush f cX cY hf z := by
    rw [← Sheaf.H.equiv₀_naturality, ha]
    exact congrArg (fun b : ToType (H.obj.obj (op (termObj Y))) ↦
      (chartDivisorPush f cX cY hf).hom.app (op (termObj Y)) b) hw
  have h := chartFinite_bdry_zero f (divSeq_shortExact cX) (divSeq_shortExact cY) a d
  change _ = bdry (divSeq_shortExact cY) 0
    ((Sheaf.H.equiv₀ (Dq cY) (termIsTerminal Y)).symm (chartDivisorGlobalPush f cX cY hf z))
  exact h.trans (congrArg (bdry (divSeq_shortExact cY) 0)
    (((Sheaf.H.equiv₀ (Dq cY) (termIsTerminal Y)).symm_apply_eq.mpr h₀.symm).symm))

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- The norm preserves degrees on Picard groups -/
theorem _root_.solution [IsProper cX] [IsProper cY] [Flat f]
    [IsLocallyNoetherian Y] (a : (divSeq cX).map (smallEtalePushforward f) ⟶ divSeq cY)
    (h₁ : a.τ₁ = chartNormGm f) (h₃ : a.τ₃ = chartDivisorPush f cX cY hf)
    (z : @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg cX)) :
    let : Algebra k X.functionField := ffAlg cX
    let : Algebra k Y.functionField := ffAlg cY
    let : AlgebraicCurve.IsCurveOver k X.functionField := WeilConjectures.isCurveOver_functionField cX
    let : AlgebraicCurve.IsCurveOver k Y.functionField := WeilConjectures.isCurveOver_functionField cY
    WeilConjectures.Curve.picDeg k Y.functionField ((picEquivH1Gm cY).symm
      (Sheaf.H.map (chartNormGm f) 1
        ((HFiniteEquiv f (Gm X) 1).symm (picEquivH1Gm cX z)))) =
      WeilConjectures.Curve.picDeg k X.functionField z := by
  let : Algebra k X.functionField := ffAlg cX
  let : Algebra k Y.functionField := ffAlg cY
  let : AlgebraicCurve.IsCurveOver k X.functionField := WeilConjectures.isCurveOver_functionField cX
  let : AlgebraicCurve.IsCurveOver k Y.functionField := WeilConjectures.isCurveOver_functionField cY
  have : CompactSpace X := compactSpace_of_isProper cX
  have : CompactSpace Y := compactSpace_of_isProper cY
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective z
  let d := (divisorEquiv cX).symm D
  let D' := divisorEquiv cY (chartDivisorGlobalPush f cX cY hf d)
  have h' : Sheaf.H.map a.τ₁ 1
      ((HFiniteEquiv f (Gm X) 1).symm (picEquivH1Gm cX (QuotientAddGroup.mk D))) =
        picEquivH1Gm cY (QuotientAddGroup.mk D') := by
    rw [picEquivH1Gm_mk, picEquivH1Gm_mk]
    have hh : (divisorEquiv cY).symm D' = chartDivisorGlobalPush f cX cY hf d :=
      (divisorEquiv cY).symm_apply_apply _
    rw [hh]
    exact chartDivisorBoundary_push f cX cY hf a h₃ d
  let w := (HFiniteEquiv f (Gm X) 1).symm (picEquivH1Gm cX (QuotientAddGroup.mk D))
  have hn : Sheaf.H.map (chartNormGm f) 1 w = picEquivH1Gm cY (QuotientAddGroup.mk D') :=
    (congrArg (fun a : (smallEtalePushforward f).obj (Gm X) ⟶ Gm Y ↦
      Sheaf.H.map a 1 w) h₁).symm.trans h'
  have hdeg : WeilConjectures.Curve.picDeg k Y.functionField ((picEquivH1Gm cY).symm
      (picEquivH1Gm cY (QuotientAddGroup.mk D'))) =
        WeilConjectures.Curve.picDeg k X.functionField (QuotientAddGroup.mk D) := by
    rw [AddEquiv.symm_apply_apply, WeilConjectures.Curve.picDeg_mk, WeilConjectures.Curve.picDeg_mk]
    exact (chartDivisorGlobalPush_degree f cX cY hf d).trans
      (congrArg AlgebraicCurve.Divisor.degree ((divisorEquiv cX).apply_symm_apply D))
  exact (congrArg (fun v : (Gm Y).H 1 ↦
    WeilConjectures.Curve.picDeg k Y.functionField ((picEquivH1Gm cY).symm v)) hn).trans hdeg

end WeilConjectures.PoincareDuality.TraceFK
end

end
