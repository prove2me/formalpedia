-- Prove2me | solution 1 for family047_stabilization_over_commutative_rings
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T10:23:37.644438+00:00
-- url     : https://prove2.me/submissions/328f3016-4338-448e-aff0-80eb6ed72806

import Mathlib
set_option autoImplicit false

/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance.
   The coefficient-ring statement from Counterexamples PR #18.
   This file spells out its target for comparison with the complex mission. -/

namespace Family047Port

inductive Variable
  | p | s | u | F | J
  deriving DecidableEq

variable (R : Type*) [CommRing R]

noncomputable def definingPolynomial : MvPolynomial Variable R :=
  let p := MvPolynomial.X .p
  let s := MvPolynomial.X .s
  let u := MvPolynomial.X .u
  let F := MvPolynomial.X .F
  let J := MvPolynomial.X .J
  let x := s ^ 2 + u ^ 3 + p ^ 2 * F
  x ^ 2 * F - (1 + 2 * s * x) * J - p ^ 2 * J ^ 2 - p * u

abbrev SourceRing := MvPolynomial Variable R ⧸ Ideal.span {definingPolynomial R}

def Stabilization : Prop :=
  Nonempty (Polynomial (SourceRing R) ≃ₐ[R] MvPolynomial (Fin 5) R)

example :
    MvPolynomial.eval (R := ℤ) (fun
      | .p => 2
      | .s | .u | .F | .J => 1) (definingPolynomial ℤ) = 17 := by
  norm_num [definingPolynomial]

end Family047Port


/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance.
   OpenAI supplied the cylinder construction. The exact coordinate checks in
   Counterexamples PR #18 are due to Towell with Anthropic Claude assistance. -/

namespace Family047Port

variable {S : Type*} [CommRing S]

@[ext]
structure Point (S : Type*) where
  p : S
  s : S
  u : S
  f : S
  j : S

def Point.x (a : Point S) : S := a.s ^ 2 + a.u ^ 3 + a.p ^ 2 * a.f

def Point.H (a : Point S) : S :=
  a.x ^ 2 * a.f - (1 + 2 * a.s * a.x) * a.j - a.p ^ 2 * a.j ^ 2 - a.p * a.u

def Point.cubeStep (a : Point S) (t : S) : S :=
  let v := a.u + a.p ^ 2 * t
  t * (v ^ 2 + v * a.u + a.u ^ 2)

/-- Shift `u` by `p²t` while keeping the original `x,y,z` fixed. -/
def Point.shift (a : Point S) (t : S) : Point S :=
  let d := a.cubeStep t
  let b := a.s + a.p ^ 2 * a.x * d
  ⟨a.p, b, a.u + a.p ^ 2 * t, a.f - d - a.x * d * (b + a.s), a.j - a.x ^ 2 * d⟩

theorem Point.shift_x (a : Point S) (t : S) : (a.shift t).x = a.x := by
  have cube : (a.u + a.p ^ 2 * t) ^ 3 = a.u ^ 3 + a.p ^ 2 * a.cubeStep t := by
    unfold cubeStep
    ring
  change (a.s + a.p ^ 2 * a.x * a.cubeStep t) ^ 2 +
    (a.u + a.p ^ 2 * t) ^ 3 +
    a.p ^ 2 * (a.f - a.cubeStep t -
      a.x * a.cubeStep t * (a.s + a.p ^ 2 * a.x * a.cubeStep t + a.s)) = a.x
  rw [cube]
  calc
    _ = a.s ^ 2 + a.u ^ 3 + a.p ^ 2 * a.f := by ring
    _ = a.x := rfl

theorem Point.shift_H (a : Point S) (t : S) : (a.shift t).H = a.H - a.p ^ 3 * t := by
  unfold H
  rw [shift_x]
  simp only [shift]
  ring

theorem Point.shift_back (a : Point S) (t : S) : (a.shift t).shift (-t) = a := by
  have hc : (a.shift t).cubeStep (-t) = -a.cubeStep t := by
    unfold cubeStep shift
    dsimp only
    ring
  -- Keep the common cube increment and the invariant x as ring atoms.
  have hx := a.shift_x t
  apply Point.ext
  · rfl
  · change (a.shift t).s + (a.shift t).p ^ 2 * (a.shift t).x *
      (a.shift t).cubeStep (-t) = a.s
    rw [hc, hx]
    simp only [shift]
    ring
  · change (a.u + a.p ^ 2 * t) + a.p ^ 2 * -t = a.u
    ring
  · change (a.shift t).f - (a.shift t).cubeStep (-t) -
      (a.shift t).x * (a.shift t).cubeStep (-t) *
        ((a.shift t).s + (a.shift t).p ^ 2 * (a.shift t).x * (a.shift t).cubeStep (-t) +
          (a.shift t).s) = a.f
    rw [hc, hx]
    simp only [shift]
    ring
  · change (a.shift t).j - (a.shift t).x ^ 2 * (a.shift t).cubeStep (-t) = a.j
    rw [hc, hx]
    simp only [shift]
    ring

def Point.x₀ (pnt : Point S) : S := pnt.s ^ 2 + pnt.u ^ 3

def Point.ell (a : Point S) : S := a.x₀ ^ 2 * a.f - (1 + 2 * a.s * a.x₀) * a.j

def Point.em (a : Point S) : S := (1 - 2 * a.s * a.x₀) * a.f + 4 * a.s ^ 2 * a.j

def fromLinear (p s u l m : S) : Point S :=
  let x₀ := s ^ 2 + u ^ 3
  ⟨p, s, u, 4 * s ^ 2 * l + (1 + 2 * s * x₀) * m, -(1 - 2 * s * x₀) * l + x₀ ^ 2 * m⟩

theorem fromLinear_ell (p s u l m : S) : (fromLinear p s u l m).ell = l := by
  unfold fromLinear Point.ell Point.x₀
  dsimp only
  ring

theorem fromLinear_em (p s u l m : S) : (fromLinear p s u l m).em = m := by
  unfold fromLinear Point.em Point.x₀
  dsimp only
  ring

theorem fromLinear_back (a : Point S) : fromLinear a.p a.s a.u a.ell a.em = a := by
  apply Point.ext
  · rfl
  · rfl
  · rfl
  · unfold fromLinear Point.ell Point.em Point.x₀; dsimp only; ring
  · unfold fromLinear Point.ell Point.em Point.x₀; dsimp only; ring

/- Coefficients of Q in H(L) = L - p u + p² Q(L) + p⁴ F(L)³. -/
def q₀ (s u m : S) : S :=
  let x₀ := s ^ 2 + u ^ 3
  let f₀ := (1 + 2 * s * x₀) * m
  let j₀ := x₀ ^ 2 * m
  2 * x₀ * f₀ ^ 2 - 2 * s * f₀ * j₀ - j₀ ^ 2

def q₁ (s u m l : S) : S :=
  let x₀ := s ^ 2 + u ^ 3
  let f₀ := (1 + 2 * s * x₀) * m
  let j₀ := x₀ ^ 2 * m
  let f₁ := 4 * s ^ 2
  let j₁ := -(1 - 2 * s * x₀)
  (2 * x₀ * f₁ ^ 2 - 2 * s * f₁ * j₁ - j₁ ^ 2) * l +
    (4 * x₀ * f₁ * f₀ - 2 * s * (f₁ * j₀ + f₀ * j₁) - 2 * j₁ * j₀)

def linearF (s u m l : S) : S :=
  4 * s ^ 2 * l + (1 + 2 * s * (s ^ 2 + u ^ 3)) * m

theorem fromLinear_H (p s u l m : S) :
    (fromLinear p s u l m).H =
      l - p * u + p ^ 2 * (q₀ s u m + l * q₁ s u m l) + p ^ 4 * (linearF s u m l) ^ 3 := by
  unfold fromLinear Point.H Point.x q₀ q₁ linearF
  dsimp only
  ring

def h (p s u m l w : S) : S :=
  u - p * (q₀ s u m + l * q₁ s u m l) - p ^ 3 * (linearF s u m l) ^ 3 - p ^ 2 * w

def newE (p s u m l w : S) : S :=
  -w - p * (linearF s u m l) ^ 3 - q₁ s u m l * h p s u m l w

def hOfE (p s u m e : S) : S := u - p * q₀ s u m + p ^ 2 * e

def ellOfE (p s u m e : S) : S := p * hOfE p s u m e

def wOfE (p s u m e : S) : S :=
  -e - p * (linearF s u m (ellOfE p s u m e)) ^ 3 -
    q₁ s u m (ellOfE p s u m e) * hOfE p s u m e

theorem h_forward (p s u m e : S) :
    h p s u m (ellOfE p s u m e) (wOfE p s u m e) = hOfE p s u m e := by
  unfold h wOfE
  nth_rw 1 [ellOfE]
  unfold hOfE
  ring

theorem newE_forward (p s u m e : S) :
    newE p s u m (ellOfE p s u m e) (wOfE p s u m e) = e := by
  unfold newE
  rw [h_forward]
  unfold wOfE
  ring

theorem relation_iff (p s u m l w : S) :
    (fromLinear p s u l m).H + p ^ 3 * w = 0 ↔ l = p * h p s u m l w := by
  have hd : (fromLinear p s u l m).H + p ^ 3 * w = l - p * h p s u m l w := by
    rw [fromLinear_H]
    unfold h
    ring
  rw [hd, sub_eq_zero]

theorem h_backward (p s u m l w : S) (hz : l = p * h p s u m l w) :
    hOfE p s u m (newE p s u m l w) = h p s u m l w := by
  unfold hOfE newE
  let x := h p s u m l w
  change u - p * q₀ s u m + p ^ 2 *
    (-w - p * (linearF s u m l) ^ 3 - q₁ s u m l * x) = x
  have hx : p * x = l := hz.symm
  calc
    _ = u - p * (q₀ s u m + (p * x) * q₁ s u m l) -
      p ^ 3 * (linearF s u m l) ^ 3 - p ^ 2 * w := by ring
    _ = x := by rw [hx]; rfl

theorem ell_backward (p s u m l w : S) (hz : l = p * h p s u m l w) :
    ellOfE p s u m (newE p s u m l w) = l := by
  rw [ellOfE, h_backward p s u m l w hz, ← hz]

theorem w_backward (p s u m l w : S) (hz : l = p * h p s u m l w) :
    wOfE p s u m (newE p s u m l w) = w := by
  unfold wOfE
  rw [ell_backward p s u m l w hz, h_backward p s u m l w hz]
  unfold newE
  ring

section Maps

variable {B T : Type*} [CommRing B] [CommRing T] [Algebra B S] [Algebra B T]
  (f : S →ₐ[B] T)

def Point.map (a : Point S) : Point T := ⟨f a.p, f a.s, f a.u, f a.f, f a.j⟩

@[simp] theorem Point.map_p (a : Point S) : (a.map f).p = f a.p := rfl
@[simp] theorem Point.map_s (a : Point S) : (a.map f).s = f a.s := rfl
@[simp] theorem Point.map_u (a : Point S) : (a.map f).u = f a.u := rfl
@[simp] theorem Point.map_f (a : Point S) : (a.map f).f = f a.f := rfl
@[simp] theorem Point.map_j (a : Point S) : (a.map f).j = f a.j := rfl

@[simp] theorem Point.map_H (a : Point S) : f a.H = (a.map f).H := by
  simp [map_ofNat, H, x]

@[simp] theorem Point.map_shift (a : Point S) (t : S) :
    (a.shift t).map f = (a.map f).shift (f t) := by
  apply Point.ext <;> simp [shift, cubeStep, x]

@[simp] theorem Point.map_ell (a : Point S) : f a.ell = (a.map f).ell := by
  simp [map_ofNat, ell, x₀]

@[simp] theorem Point.map_em (a : Point S) : f a.em = (a.map f).em := by
  simp [map_ofNat, em, x₀]

@[simp] theorem map_fromLinear (p s u l m : S) :
    (fromLinear p s u l m).map f = fromLinear (f p) (f s) (f u) (f l) (f m) := by
  apply Point.ext <;> simp [map_ofNat, fromLinear]

@[simp] theorem map_newE (p s u m l w : S) :
    f (newE p s u m l w) = newE (f p) (f s) (f u) (f m) (f l) (f w) := by
  simp [map_ofNat, newE, h, q₀, q₁, linearF]

@[simp] theorem map_ellOfE (p s u m e : S) :
    f (ellOfE p s u m e) = ellOfE (f p) (f s) (f u) (f m) (f e) := by
  simp [map_ofNat, ellOfE, hOfE, q₀]

@[simp] theorem map_wOfE (p s u m e : S) :
    f (wOfE p s u m e) = wOfE (f p) (f s) (f u) (f m) (f e) := by
  simp [map_ofNat, wOfE, ellOfE, hOfE, q₀, q₁, linearF]

end Maps

end Family047Port


/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance.
   OpenAI supplied the cylinder construction. The exact coordinate checks in
   Counterexamples PR #18 are due to Towell with Anthropic Claude assistance. -/

namespace Family047Port

noncomputable section

open MvPolynomial

private def pointAt {S : Type*} (f : Variable → S) : Point S :=
  ⟨f .p, f .s, f .u, f .F, f .J⟩

private def Point.coordinate {S : Type*} (a : Point S) : Variable → S
  | .p => a.p
  | .s => a.s
  | .u => a.u
  | .F => a.f
  | .J => a.j

@[simp] private theorem pointAt_coordinate {S : Type*} (a : Point S) :
    pointAt a.coordinate = a := by cases a; rfl

variable (R : Type*) [CommRing R]

private abbrev Cylinder := Polynomial (SourceRing R)
private abbrev FreeRing := MvPolynomial (Fin 5) R

private def sourceProjection : MvPolynomial Variable R →ₐ[R] SourceRing R :=
  Ideal.Quotient.mkₐ R (Ideal.span {definingPolynomial R})

private theorem sourceProjection_H : sourceProjection R (definingPolynomial R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem aeval_H {S : Type*} [CommRing S] [Algebra R S] (f : Variable → S) :
    aeval f (definingPolynomial R) = (pointAt f).H := by
  simp [definingPolynomial, Point.H, Point.x, pointAt, map_ofNat]

private def sourceCoordinate : Variable → Cylinder R :=
  fun i => Polynomial.C (sourceProjection R (X i))

private def sourcePoint : Point (Cylinder R) := pointAt (sourceCoordinate R)

private theorem sourcePoint_H : (sourcePoint R).H = 0 := by
  have heval :
      aeval (sourceCoordinate R) =
        (Polynomial.CAlgHom (R := R)).comp (sourceProjection R) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [sourceCoordinate]
  rw [sourcePoint, ← aeval_H R, heval, AlgHom.comp_apply, sourceProjection_H, map_zero]

private def middle : Point (Cylinder R) := (sourcePoint R).shift Polynomial.X

private def freeL : FreeRing R := ellOfE (X 0) (X 1) (X 2) (X 3) (X 4)
private def freeW : FreeRing R := wOfE (X 0) (X 1) (X 2) (X 3) (X 4)

private def freePoint : Point (FreeRing R) :=
  fromLinear (X 0) (X 1) (X 2) (freeL R) (X 3)

private def imagePoint : Point (FreeRing R) := (freePoint R).shift (-freeW R)

private theorem imagePoint_H : (imagePoint R).H = 0 := by
  rw [imagePoint, Point.shift_H, mul_neg, sub_neg_eq_add]
  change (fromLinear (X 0) (X 1) (X 2) (freeL R) (X 3)).H + (X 0) ^ 3 * freeW R = 0
  rw [relation_iff]
  unfold freeL freeW
  rw [h_forward]
  rfl

private def coeffMap : SourceRing R →ₐ[R] FreeRing R :=
  let f := aeval (imagePoint R).coordinate
  Ideal.Quotient.liftₐ (Ideal.span {definingPolynomial R}) f fun a ha =>
    (show Ideal.span {definingPolynomial R} ≤ RingHom.ker f.toRingHom from
      Ideal.span_le.mpr (by
        intro x hx
        obtain rfl := Set.mem_singleton_iff.mp hx
        change aeval (imagePoint R).coordinate (definingPolynomial R) = 0
        rw [aeval_H R, pointAt_coordinate, imagePoint_H])) ha

@[simp] private theorem coeffMap_projection_X (i : Variable) :
    coeffMap R (sourceProjection R (X i)) = (imagePoint R).coordinate i := by
  change aeval (imagePoint R).coordinate (X i) = _
  exact aeval_X _ _

private def forward : Cylinder R →ₐ[R] FreeRing R :=
  Polynomial.aevalTower (coeffMap R) (freeW R)

@[simp] private theorem forward_X : forward R Polynomial.X = freeW R := by simp [forward]

private theorem forward_coordinate (i : Variable) :
    forward R (sourceCoordinate R i) = (imagePoint R).coordinate i := by
  rw [sourceCoordinate, forward, Polynomial.aevalTower_C, coeffMap_projection_X]

private theorem forward_point :
    (sourcePoint R).map (forward R) = imagePoint R := by
  apply Point.ext
  · exact forward_coordinate R .p
  · exact forward_coordinate R .s
  · exact forward_coordinate R .u
  · exact forward_coordinate R .F
  · exact forward_coordinate R .J

private theorem forward_middle :
    (middle R).map (forward R) = freePoint R := by
  rw [middle, Point.map_shift, forward_point]
  change ((freePoint R).shift (-freeW R)).shift (forward R Polynomial.X) = _
  simpa only [forward_X, neg_neg] using (freePoint R).shift_back (-freeW R)

private def backwardCoordinate : Fin 5 → Cylinder R :=
  ![(middle R).p, (middle R).s, (middle R).u, (middle R).em,
    newE (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X]

private def backward : FreeRing R →ₐ[R] Cylinder R :=
  aeval (backwardCoordinate R)

@[simp] private theorem backward_X (i : Fin 5) :
    backward R (X i) = backwardCoordinate R i := by simp [backward]

private theorem backward_X0 : backward R (X 0) = (middle R).p := by rw [backward_X]; rfl
private theorem backward_X1 : backward R (X 1) = (middle R).s := by rw [backward_X]; rfl
private theorem backward_X2 : backward R (X 2) = (middle R).u := by rw [backward_X]; rfl
private theorem backward_X3 : backward R (X 3) = (middle R).em := by rw [backward_X]; rfl
private theorem backward_X4 :
    backward R (X 4) =
      newE (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X := by
  rw [backward_X]
  rfl

private theorem forward_ell : forward R (middle R).ell = freeL R := by
  rw [Point.map_ell (forward R) (middle R), forward_middle]
  exact fromLinear_ell _ _ _ _ _

private theorem forward_em : forward R (middle R).em = X 3 := by
  rw [Point.map_em (forward R) (middle R), forward_middle]
  exact fromLinear_em _ _ _ _ _

private theorem forward_p : forward R (middle R).p = X 0 :=
  congrArg Point.p (forward_middle R)

private theorem forward_s : forward R (middle R).s = X 1 :=
  congrArg Point.s (forward_middle R)

private theorem forward_u : forward R (middle R).u = X 2 :=
  congrArg Point.u (forward_middle R)

private theorem forward_backward :
    (forward R).comp (backward R) = AlgHom.id R (FreeRing R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, backward_X]
  fin_cases i
  · exact forward_p R
  · exact forward_s R
  · exact forward_u R
  · exact forward_em R
  · change forward R
        (newE (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X) = X 4
    rw [map_newE (B := R) (S := Cylinder R) (T := FreeRing R) (forward R)
      (middle R).p (middle R).s (middle R).u (middle R).em (middle R).ell Polynomial.X]
    simp only [forward_p, forward_s, forward_u, forward_em, forward_ell,
      forward_X, freeL, freeW, newE_forward]

private theorem middle_relation :
    (middle R).ell = (middle R).p * h (middle R).p (middle R).s (middle R).u
      (middle R).em (middle R).ell Polynomial.X := by
  apply (relation_iff _ _ _ _ _ _).mp
  rw [fromLinear_back, middle, Point.shift_H, sourcePoint_H]
  change 0 - (sourcePoint R).p ^ 3 * Polynomial.X + (sourcePoint R).p ^ 3 * Polynomial.X = 0
  ring

private theorem backward_L : backward R (freeL R) = (middle R).ell := by
  unfold freeL
  rw [map_ellOfE (B := R) (S := FreeRing R) (T := Cylinder R) (backward R)
    (X 0) (X 1) (X 2) (X 3) (X 4)]
  rw [backward_X0, backward_X1, backward_X2, backward_X3, backward_X4]
  exact ell_backward (middle R).p (middle R).s (middle R).u (middle R).em
    (middle R).ell Polynomial.X (middle_relation R)

private theorem backward_W : backward R (freeW R) = Polynomial.X := by
  unfold freeW
  rw [map_wOfE (B := R) (S := FreeRing R) (T := Cylinder R) (backward R)
    (X 0) (X 1) (X 2) (X 3) (X 4)]
  rw [backward_X0, backward_X1, backward_X2, backward_X3, backward_X4]
  exact w_backward (middle R).p (middle R).s (middle R).u (middle R).em
    (middle R).ell Polynomial.X (middle_relation R)

private theorem backward_point :
    (freePoint R).map (backward R) = middle R := by
  rw [freePoint, map_fromLinear]
  rw [backward_X0, backward_X1, backward_X2, backward_L, backward_X3]
  exact fromLinear_back (middle R)

private theorem backward_image :
    (imagePoint R).map (backward R) = sourcePoint R := by
  rw [imagePoint, Point.map_shift, backward_point, map_neg]
  simp only [backward_W, middle, Point.shift_back]

private theorem backward_forward :
    (backward R).comp (forward R) = AlgHom.id R (Cylinder R) := by
  apply Polynomial.algHom_ext'
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change backward R (forward R (sourceCoordinate R i)) = sourceCoordinate R i
    rw [forward_coordinate]
    have hi := congrArg (fun a : Point (Cylinder R) => a.coordinate i) (backward_image R)
    cases i <;> simpa only [Point.coordinate, Point.map_p, Point.map_s, Point.map_u,
      Point.map_f, Point.map_j, sourcePoint, pointAt, sourceCoordinate]
      using hi
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, forward_X, backward_W]

/-- Explicit cylinder isomorphism over any commutative coefficient ring. -/
def cylinderEquiv : Polynomial (SourceRing R) ≃ₐ[R] MvPolynomial (Fin 5) R :=
  AlgEquiv.ofAlgHom (forward R) (backward R) (forward_backward R) (backward_forward R)

theorem stabilization : Stabilization R := ⟨cylinderEquiv R⟩


end
end Family047Port


/- SPDX-License-Identifier: MIT
   Alexander Richard Towell, with OpenAI Codex assistance. -/

namespace Family047Port

noncomputable section

open MvPolynomial

private def coordinateIndices : Variable ≃ Fin 5 where
  toFun
    | .p => 0
    | .s => 1
    | .u => 2
    | .F => 3
    | .J => 4
  invFun i := ![Variable.p, Variable.s, Variable.u, Variable.F, Variable.J] i
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

variable (R : Type*) [CommRing R]

def indexedPolynomial : MvPolynomial (Fin 5) R :=
  let v : Fin 5 → MvPolynomial (Fin 5) R := X
  let x := v 1 ^ 2 + v 2 ^ 3 + v 0 ^ 2 * v 3
  x ^ 2 * v 3 - (1 + 2 * v 1 * x) * v 4 - v 0 ^ 2 * v 4 ^ 2 - v 0 * v 2

private theorem rename_definingPolynomial :
    renameEquiv R coordinateIndices (definingPolynomial R) = indexedPolynomial R := by
  simp [definingPolynomial, indexedPolynomial, renameEquiv_apply, coordinateIndices, map_ofNat]

private def indexedSourceEquiv :
    SourceRing R ≃ₐ[R] MvPolynomial (Fin 5) R ⧸ Ideal.span {indexedPolynomial R} := by
  refine Ideal.quotientEquivAlg _ _ (renameEquiv R coordinateIndices) ?_
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun h => Ideal.span {h}) (rename_definingPolynomial R).symm

theorem stabilization_indexed :
    Nonempty (Polynomial (MvPolynomial (Fin 5) R ⧸ Ideal.span {indexedPolynomial R})
      ≃ₐ[R] MvPolynomial (Fin 5) R) :=
  ⟨(Polynomial.mapAlgEquiv (indexedSourceEquiv R).symm).trans (cylinderEquiv R)⟩


end
end Family047Port

theorem solution (R : Type*) [CommRing R] :
    let v : Fin 5 → MvPolynomial (Fin 5) R := MvPolynomial.X
    let x := v 1 ^ 2 + v 2 ^ 3 + v 0 ^ 2 * v 3
    let H := x ^ 2 * v 3 - (1 + 2 * v 1 * x) * v 4 - v 0 ^ 2 * v 4 ^ 2 - v 0 * v 2
    Nonempty (Polynomial (MvPolynomial (Fin 5) R ⧸ Ideal.span {H})
      ≃ₐ[R] MvPolynomial (Fin 5) R) :=
  Family047Port.stabilization_indexed R
