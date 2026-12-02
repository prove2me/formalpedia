-- Prove2me | solution 1 for LefebvreVariations.fiducial_d5
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T15:34:53.414177+00:00
-- url     : https://prove2.me/submissions/64722566-a72d-4d70-af5b-110889aa2f3d

import Mathlib

set_option autoImplicit false

section FiducialD5Helpers

private structure F1 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private structure F2 where
  a : F1
  b : F1
  deriving DecidableEq

private structure F3 where
  a : F2
  b : F2
  deriving DecidableEq

private structure F4 where
  a : F3
  b : F3
  deriving DecidableEq

private structure F5 where
  a : F4
  b : F4
  deriving DecidableEq

private def F1.add (x y : F1) : F1 := ⟨x.a + y.a, x.b + y.b⟩
private def F1.sub (x y : F1) : F1 := ⟨x.a - y.a, x.b - y.b⟩
private def F1.neg (x : F1) : F1 := ⟨-x.a, -x.b⟩
private def F1.mul (x y : F1) : F1 := ⟨x.a * y.a + 3 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
private def F1.smul (k : ℤ) (x : F1) : F1 := ⟨k * x.a, k * x.b⟩

private def F2.add (x y : F2) : F2 := ⟨x.a.add y.a, x.b.add y.b⟩
private def F2.sub (x y : F2) : F2 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def F2.neg (x : F2) : F2 := ⟨x.a.neg, x.b.neg⟩
private def F2.mul (x y : F2) : F2 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (p2.smul 5), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def F2.smul (k : ℤ) (x : F2) : F2 := ⟨x.a.smul k, x.b.smul k⟩

private def F3.add (x y : F3) : F3 := ⟨x.a.add y.a, x.b.add y.b⟩
private def F3.sub (x y : F3) : F3 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def F3.neg (x : F3) : F3 := ⟨x.a.neg, x.b.neg⟩
private def F3.mul (x y : F3) : F3 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (F2.mul ⟨⟨10, 0⟩, ⟨2, 0⟩⟩ p2), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def F3.smul (k : ℤ) (x : F3) : F3 := ⟨x.a.smul k, x.b.smul k⟩

private def d4Const : F3 := ⟨⟨⟨(-5 : ℤ), (10 : ℤ)⟩, ⟨(1 : ℤ), (2 : ℤ)⟩⟩, ⟨⟨(3 : ℤ), (-1 : ℤ)⟩, ⟨(1 : ℤ), (0 : ℤ)⟩⟩⟩
private def F4.zero : F4 := ⟨⟨⟨⟨0,0⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩, ⟨⟨⟨0,0⟩,⟨0,0⟩⟩,⟨⟨0,0⟩,⟨0,0⟩⟩⟩⟩
private def F4.add (x y : F4) : F4 := ⟨x.a.add y.a, x.b.add y.b⟩
private def F4.sub (x y : F4) : F4 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def F4.neg (x : F4) : F4 := ⟨x.a.neg, x.b.neg⟩
private def F4.mul (x y : F4) : F4 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (d4Const.mul p2), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def F4.smul (k : ℤ) (x : F4) : F4 := ⟨x.a.smul k, x.b.smul k⟩

private def F5.zero : F5 := ⟨F4.zero, F4.zero⟩
private def F5.add (x y : F5) : F5 := ⟨x.a.add y.a, x.b.add y.b⟩
private def F5.conj (x : F5) : F5 := ⟨x.a, x.b.neg⟩
private def F5.mul (x y : F5) : F5 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.sub p2, ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def F5.normSq (x : F5) : F4 := (x.a.mul x.a).add (x.b.mul x.b)

private def phi5 : ℕ → F5
  | 0 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(32 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 1 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(-16 : ℤ), (-16 : ℤ)⟩⟩, ⟨⟨(-16 : ℤ), (0 : ℤ)⟩, ⟨(8 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(40 : ℤ), (-20 : ℤ)⟩, ⟨(12 : ℤ), (-12 : ℤ)⟩⟩, ⟨⟨(12 : ℤ), (-3 : ℤ)⟩, ⟨(4 : ℤ), (-3 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(40 : ℤ), (0 : ℤ)⟩, ⟨(8 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(4 : ℤ), (0 : ℤ)⟩, ⟨(4 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (20 : ℤ)⟩, ⟨(-16 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-1 : ℤ), (4 : ℤ)⟩, ⟨(-5 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 2 => ⟨⟨⟨⟨⟨(40 : ℤ), (-20 : ℤ)⟩, ⟨(-8 : ℤ), (12 : ℤ)⟩⟩, ⟨⟨(6 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(-10 : ℤ), (0 : ℤ)⟩, ⟨(-2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-6 : ℤ), (-1 : ℤ)⟩, ⟨(2 : ℤ), (1 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(20 : ℤ), (0 : ℤ)⟩, ⟨(-12 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(8 : ℤ), (-10 : ℤ)⟩, ⟨(0 : ℤ), (2 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (30 : ℤ)⟩, ⟨(-24 : ℤ), (-2 : ℤ)⟩⟩, ⟨⟨(3 : ℤ), (8 : ℤ)⟩, ⟨(-7 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 3 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (-8 : ℤ)⟩⟩, ⟨⟨(-2 : ℤ), (0 : ℤ)⟩, ⟨(6 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (20 : ℤ)⟩, ⟨(-12 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-9 : ℤ), (1 : ℤ)⟩, ⟨(-1 : ℤ), (1 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(-8 : ℤ), (16 : ℤ)⟩⟩, ⟨⟨(12 : ℤ), (10 : ℤ)⟩, ⟨(-4 : ℤ), (2 : ℤ)⟩⟩⟩, ⟨⟨⟨(20 : ℤ), (-20 : ℤ)⟩, ⟨(16 : ℤ), (-8 : ℤ)⟩⟩, ⟨⟨(7 : ℤ), (-3 : ℤ)⟩, ⟨(3 : ℤ), (-3 : ℤ)⟩⟩⟩⟩⟩
  | _ => ⟨⟨⟨⟨⟨(20 : ℤ), (20 : ℤ)⟩, ⟨(4 : ℤ), (12 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (10 : ℤ)⟩, ⟨(4 : ℤ), (-2 : ℤ)⟩⟩⟩, ⟨⟨⟨(-10 : ℤ), (-10 : ℤ)⟩, ⟨(2 : ℤ), (2 : ℤ)⟩⟩, ⟨⟨(-2 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(20 : ℤ), (20 : ℤ)⟩, ⟨(12 : ℤ), (4 : ℤ)⟩⟩, ⟨⟨(6 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (-4 : ℤ)⟩⟩⟩, ⟨⟨⟨(30 : ℤ), (10 : ℤ)⟩, ⟨(-6 : ℤ), (-10 : ℤ)⟩⟩, ⟨⟨(16 : ℤ), (6 : ℤ)⟩, ⟨(-6 : ℤ), (-4 : ℤ)⟩⟩⟩⟩⟩

private def z5 : ℕ → F5
  | 0 => ⟨⟨⟨⟨⟨(8 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 1 => ⟨⟨⟨⟨⟨(-2 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(2 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 2 => ⟨⟨⟨⟨⟨(-2 : ℤ), (0 : ℤ)⟩, ⟨(-2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-1 : ℤ), (0 : ℤ)⟩, ⟨(1 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 3 => ⟨⟨⟨⟨⟨(-2 : ℤ), (0 : ℤ)⟩, ⟨(-2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(1 : ℤ), (0 : ℤ)⟩, ⟨(-1 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | _ => ⟨⟨⟨⟨⟨(-2 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-2 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩

private def norm5 : F4 :=
  (List.range 5).foldl (fun acc x => acc.add (phi5 x).normSq) F4.zero

private def check5Pair (a b : ℕ) : Bool :=
  let rhs := (norm5.mul norm5).smul 64
  let s := (List.range 5).foldl (fun acc x =>
    acc.add (((phi5 x).conj.mul (z5 ((b * x) % 5))).mul (phi5 ((x + a) % 5)))) F5.zero
  s.normSq.smul 6 == rhs

private def check5All : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b =>
    if a == 0 && b == 0 then true else check5Pair a b

private lemma check5_ok : check5All = true := by decide +kernel

private lemma fiducial_of_unnormalized {d : ℕ} [NeZero d]
    (φ : ZMod d → ℂ) (c : ℝ) (hc : 0 < c) (hN : 0 < ∑ x : ZMod d, Complex.normSq (φ x))
    (h : ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
      ((d : ℝ) + 1) * Complex.normSq (∑ x : ZMod d,
        star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a))) =
      c ^ 2 * (∑ x : ZMod d, Complex.normSq (φ x)) ^ 2) :
    ∃ ψ : ZMod d → ℂ,
      (∑ x : ZMod d, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
        Complex.normSq (∑ x : ZMod d, star (ψ x) *
          (ZMod.stdAddChar (b * x) * ψ (x + a))) = (((d : ℕ) : ℝ) + 1)⁻¹ := by
  let N : ℝ := ∑ x : ZMod d, Complex.normSq (φ x)
  let s : ℝ := Real.sqrt N
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hN
  have hs_sq : s ^ 2 = N := Real.sq_sqrt hN.le
  refine ⟨fun x => ((s : ℂ)⁻¹) * φ x, ?_, ?_⟩
  · have hsum : ∑ x : ZMod d, Complex.normSq ((s : ℂ)⁻¹ * φ x) = (s ^ 2)⁻¹ * N := by
      simp only [map_mul, map_inv₀, Complex.normSq_ofReal, ← Finset.mul_sum, sq, N]
    rw [hsum, hs_sq, inv_mul_cancel₀ hN.ne']
  · intro a b hab
    have h1 := h a b hab
    have hfac : ∑ x : ZMod d, star ((s : ℂ)⁻¹ * φ x) * (ZMod.stdAddChar (b * x) * ((s : ℂ)⁻¹ * φ (x + a))) =
        ((s ^ 2 * c : ℝ) : ℂ)⁻¹ * ∑ x : ZMod d, star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsc : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by simp
      rw [star_mul', hsc]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast
      field_simp [hc0, hs0]
    rw [hfac, map_mul, map_inv₀, Complex.normSq_ofReal]
    have hnc : (N * c) ^ 2 ≠ 0 := by positivity
    have hmul_eq : ((d : ℝ) + 1) * (((s ^ 2 * c) ^ 2)⁻¹ *
        Complex.normSq (∑ x : ZMod d, star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a)))) = 1 := by
      calc ((d : ℝ) + 1) * (((s ^ 2 * c) ^ 2)⁻¹ * Complex.normSq _)
          = ((s ^ 2 * c) ^ 2)⁻¹ * (((d : ℝ) + 1) * Complex.normSq _) := by ring
        _ = ((s ^ 2 * c) ^ 2)⁻¹ * (c ^ 2 * N ^ 2) := by rw [h1]
        _ = ((N * c) ^ 2)⁻¹ * (N * c) ^ 2 := by rw [hs_sq]; ring
        _ = 1 := inv_mul_cancel₀ hnc
    have hns_sq : ((s ^ 2 * c) * (s ^ 2 * c))⁻¹ = ((s ^ 2 * c) ^ 2)⁻¹ := by ring
    rw [hns_sq]
    exact eq_inv_of_mul_eq_one_right hmul_eq

private lemma stdAddChar_val_pow {d : ℕ} [NeZero d] (u : ZMod d) :
    ZMod.stdAddChar u = (ZMod.stdAddChar (1 : ZMod d)) ^ u.val := by
  have hu : u = u.val • (1 : ZMod d) := by simp
  conv_lhs => rw [hu]
  exact AddChar.map_nsmul_eq_pow _ _ _

private lemma stdAddChar_pow_d {d : ℕ} [NeZero d] :
    (ZMod.stdAddChar (1 : ZMod d)) ^ d = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have hd : d • (1 : ZMod d) = 0 := by simp
  rw [hd, AddChar.map_zero_eq_one]

private lemma stdAddChar_mul_star {d : ℕ} [NeZero d] (u : ZMod d) :
    ZMod.stdAddChar u * star (ZMod.stdAddChar u) = 1 := by
  have hu : u = ((u.val : ℤ) : ZMod d) := by simp
  rw [hu, ZMod.stdAddChar_coe]
  set t : ℝ := 2 * Real.pi * (u.val : ℝ) / (d : ℝ)
  have harg : (2 * Real.pi * Complex.I * ((u.val : ℤ) : ℂ) / (d : ℕ) : ℂ) = (t : ℂ) * Complex.I := by
    dsimp [t]; push_cast; ring
  rw [harg]
  have hconj : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-((t : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma foldl_range_eval {α β : Type*} [AddCommMonoid β]
    (addA : α → α → α) (ev : α → β) (hadd : ∀ u v, ev (addA u v) = ev u + ev v)
    (f : ℕ → α) (n : ℕ) (init : α) :
    ev ((List.range n).foldl (fun acc x => addA acc (f x)) init) =
      ev init + ∑ i ∈ Finset.range n, ev (f i) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hadd, ih, Finset.sum_range_succ, add_assoc]

private lemma zmod_sum_eq_range {d : ℕ} [NeZero d] {β : Type*} [AddCommMonoid β]
    (f : ℕ → β) :
    (∑ x : ZMod d, f x.val) = ∑ i ∈ Finset.range d, f i := by
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    change (∑ x : Fin (m + 1), f x.val) = ∑ i ∈ Finset.range (m + 1), f i
    exact Fin.sum_univ_eq_sum_range f (m + 1)

private lemma zeta5_val :
    (8 : ℂ) * ZMod.stdAddChar (1 : ZMod 5) =
      2 * (Real.sqrt 5 : ℂ) - 2 + 2 * (Real.sqrt (10 + 2 * Real.sqrt 5) : ℂ) * Complex.I := by
  set ζ := ZMod.stdAddChar (1 : ZMod 5)
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (5 : ℕ) : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h1 : ζ = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [← harg]
    exact ZMod.stdAddChar_coe (N := 5) 1
  have hcs : ζ = (Real.cos (2 * Real.pi / 5) : ℂ) + (Real.sin (2 * Real.pi / 5) : ℂ) * Complex.I := by
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpow : ζ ^ 5 = 1 := stdAddChar_pow_d
  have hne : ζ ≠ 1 := by
    intro heq
    have h0 : (1 : ZMod 5) = 0 := ZMod.injective_stdAddChar (by simpa [ζ] using heq)
    exact absurd h0 (by decide)
  have hcyc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by linear_combination hpow
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hst : ζ * star ζ = 1 := stdAddChar_mul_star 1
  have hst4 : star ζ = ζ ^ 4 := by
    have hmul : ζ * star ζ = ζ * ζ ^ 4 := by rw [hst, ← pow_succ', hpow]
    exact mul_left_cancel₀ (by intro hz; rw [hz] at hst; norm_num at hst) hmul
  have hsum : ζ + star ζ = ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    rw [hcs]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hquadC : (ζ + star ζ) ^ 2 + (ζ + star ζ) - 1 = 0 := by
    rw [hst4]
    linear_combination hcyc + (ζ ^ 3 + 2) * hpow
  rw [hsum] at hquadC
  have hquadR : (2 * Real.cos (2 * Real.pi / 5)) ^ 2 + (2 * Real.cos (2 * Real.pi / 5)) - 1 = 0 := by
    have hquadC' : (((2 * Real.cos (2 * Real.pi / 5)) ^ 2 + (2 * Real.cos (2 * Real.pi / 5)) - 1 : ℝ) : ℂ) = 0 := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using hquadC
    exact Complex.ofReal_eq_zero.mp hquadC'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_eq : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have hsq : (4 * Real.cos (2 * Real.pi / 5) + 1) ^ 2 = 5 := by linarith
    have hnn : 0 ≤ 4 * Real.cos (2 * Real.pi / 5) + 1 := by linarith
    have hrt : 4 * Real.cos (2 * Real.pi / 5) + 1 = Real.sqrt 5 := by
      conv_rhs => rw [← hsq]
      exact (Real.sqrt_sq hnn).symm
    linarith
  have hsin_eq : Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq : (4 * Real.sin (2 * Real.pi / 5)) ^ 2 = 10 + 2 * Real.sqrt 5 := by
      rw [hcos_eq] at hsc
      nlinarith
    have hnn : 0 ≤ 4 * Real.sin (2 * Real.pi / 5) := by linarith
    have hrt : 4 * Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) := by
      conv_rhs => rw [← hsq]
      exact (Real.sqrt_sq hnn).symm
    linarith
  rw [hcs, hcos_eq, hsin_eq]
  push_cast; ring

private noncomputable def evalF1 (x : F1) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3
private noncomputable def evalF2 (x : F2) : ℝ := evalF1 x.a + evalF1 x.b * Real.sqrt 5
private noncomputable def evalF3 (x : F3) : ℝ := evalF2 x.a + evalF2 x.b * Real.sqrt (10 + 2 * Real.sqrt 5)
private noncomputable def d4Real : ℝ :=
  (-Real.sqrt 3 + Real.sqrt 5 + 3) * Real.sqrt (10 + 2 * Real.sqrt 5) +
    2 * Real.sqrt 3 * Real.sqrt 5 + 10 * Real.sqrt 3 + Real.sqrt 5 - 5
private lemma d4Real_nonneg : 0 ≤ d4Real := by
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have h3_le_5 : Real.sqrt 3 ≤ Real.sqrt 5 := by nlinarith
  have h3_ge_1 : 1 ≤ Real.sqrt 3 := by nlinarith
  have hR1_nn : 0 ≤ Real.sqrt (10 + 2 * Real.sqrt 5) := Real.sqrt_nonneg _
  have ht1 : 0 ≤ (-Real.sqrt 3 + Real.sqrt 5 + 3) * Real.sqrt (10 + 2 * Real.sqrt 5) := by
    have : 0 ≤ -Real.sqrt 3 + Real.sqrt 5 + 3 := by linarith
    exact mul_nonneg this hR1_nn
  dsimp [d4Real]
  nlinarith
private noncomputable def evalF4 (x : F4) : ℝ := evalF3 x.a + evalF3 x.b * Real.sqrt d4Real
private noncomputable def evalF5 (x : F5) : ℂ := (evalF4 x.a : ℂ) + (evalF4 x.b : ℂ) * Complex.I

private lemma evalF1_add (x y : F1) : evalF1 (x.add y) = evalF1 x + evalF1 y := by
  simp only [evalF1, F1.add, Int.cast_add]; ring
private lemma evalF1_sub (x y : F1) : evalF1 (x.sub y) = evalF1 x - evalF1 y := by
  simp only [evalF1, F1.sub, Int.cast_sub]; ring
private lemma evalF1_neg (x : F1) : evalF1 x.neg = -evalF1 x := by
  simp only [evalF1, F1.neg, Int.cast_neg]; ring
private lemma evalF1_smul (k : ℤ) (x : F1) : evalF1 (x.smul k) = (k : ℝ) * evalF1 x := by
  simp only [evalF1, F1.smul, Int.cast_mul]; ring
private lemma evalF1_mul (x y : F1) : evalF1 (x.mul y) = evalF1 x * evalF1 y := by
  have hw3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [evalF1, F1.mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hw3

private lemma evalF2_add (x y : F2) : evalF2 (x.add y) = evalF2 x + evalF2 y := by
  simp only [evalF2, F2.add, evalF1_add]; ring
private lemma evalF2_sub (x y : F2) : evalF2 (x.sub y) = evalF2 x - evalF2 y := by
  simp only [evalF2, F2.sub, evalF1_sub]; ring
private lemma evalF2_neg (x : F2) : evalF2 x.neg = -evalF2 x := by
  simp only [evalF2, F2.neg, evalF1_neg]; ring
private lemma evalF2_smul (k : ℤ) (x : F2) : evalF2 (x.smul k) = (k : ℝ) * evalF2 x := by
  simp only [evalF2, F2.smul, evalF1_smul]; ring
private lemma evalF2_mul (x y : F2) : evalF2 (x.mul y) = evalF2 x * evalF2 y := by
  have hw5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [evalF2, F2.mul, evalF1_add, evalF1_sub, evalF1_smul, evalF1_mul, Int.cast_ofNat]
  linear_combination -(evalF1 x.b * evalF1 y.b) * hw5

private lemma evalF3_add (x y : F3) : evalF3 (x.add y) = evalF3 x + evalF3 y := by
  simp only [evalF3, F3.add, evalF2_add]; ring
private lemma evalF3_sub (x y : F3) : evalF3 (x.sub y) = evalF3 x - evalF3 y := by
  simp only [evalF3, F3.sub, evalF2_sub]; ring
private lemma evalF3_neg (x : F3) : evalF3 x.neg = -evalF3 x := by
  simp only [evalF3, F3.neg, evalF2_neg]; ring
private lemma evalF3_smul (k : ℤ) (x : F3) : evalF3 (x.smul k) = (k : ℝ) * evalF3 x := by
  simp only [evalF3, F3.smul, evalF2_smul]; ring
private lemma evalF3_mul (x y : F3) : evalF3 (x.mul y) = evalF3 x * evalF3 y := by
  have hR1 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hd : evalF2 ⟨⟨10, 0⟩, ⟨2, 0⟩⟩ = 10 + 2 * Real.sqrt 5 := by simp [evalF2, evalF1]
  simp only [evalF3, F3.mul, evalF2_add, evalF2_sub, evalF2_mul, hd]
  linear_combination -(evalF2 x.b * evalF2 y.b) * hR1

private lemma evalF4_zero : evalF4 F4.zero = 0 := by simp [evalF4, F4.zero, evalF3, evalF2, evalF1]
private lemma evalF4_add (x y : F4) : evalF4 (x.add y) = evalF4 x + evalF4 y := by
  simp only [evalF4, F4.add, evalF3_add]; ring
private lemma evalF4_sub (x y : F4) : evalF4 (x.sub y) = evalF4 x - evalF4 y := by
  simp only [evalF4, F4.sub, evalF3_sub]; ring
private lemma evalF4_neg (x : F4) : evalF4 x.neg = -evalF4 x := by
  simp only [evalF4, F4.neg, evalF3_neg]; ring
private lemma evalF4_smul (k : ℤ) (x : F4) : evalF4 (x.smul k) = (k : ℝ) * evalF4 x := by
  simp only [evalF4, F4.smul, evalF3_smul]; ring
private lemma evalF4_mul (x y : F4) : evalF4 (x.mul y) = evalF4 x * evalF4 y := by
  have hd_sq : Real.sqrt d4Real ^ 2 = d4Real := Real.sq_sqrt d4Real_nonneg
  have hd : evalF3 d4Const = d4Real := by
    simp only [d4Const, evalF3, evalF2, evalF1, d4Real, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    ring
  simp only [evalF4, F4.mul, evalF3_add, evalF3_sub, evalF3_mul, hd]
  linear_combination -(evalF3 x.b * evalF3 y.b) * hd_sq

private lemma evalF5_zero : evalF5 F5.zero = 0 := by simp [evalF5, F5.zero, evalF4_zero]
private lemma evalF5_add (x y : F5) : evalF5 (x.add y) = evalF5 x + evalF5 y := by
  simp only [evalF5, F5.add, evalF4_add, Complex.ofReal_add]; ring
private lemma evalF5_conj (x : F5) : evalF5 x.conj = starRingEnd ℂ (evalF5 x) := by
  simp only [evalF5, F5.conj, evalF4_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring
private lemma evalF5_mul (x y : F5) : evalF5 (x.mul y) = evalF5 x * evalF5 y := by
  simp only [evalF5, F5.mul, evalF4_add, evalF4_sub, evalF4_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination -(evalF4 x.b : ℂ) * (evalF4 y.b : ℂ) * Complex.I_sq
private lemma evalF5_normSq (x : F5) : evalF4 x.normSq = Complex.normSq (evalF5 x) := by
  have hre : (evalF5 x).re = evalF4 x.a := by simp [evalF5]
  have him : (evalF5 x).im = evalF4 x.b := by simp [evalF5]
  rw [Complex.normSq_apply, hre, him, F5.normSq, evalF4_add, evalF4_mul, evalF4_mul]
private lemma evalF5_z5 {k : ℕ} (hk : k < 5) :
    evalF5 (z5 k) = (8 : ℂ) * (ZMod.stdAddChar (1 : ZMod 5)) ^ k := by
  set ζ := ZMod.stdAddChar (1 : ZMod 5)
  set w5 : ℂ := (Real.sqrt 5 : ℂ)
  set R1 : ℂ := (Real.sqrt (10 + 2 * Real.sqrt 5) : ℂ)
  have hz : (8 : ℂ) * ζ = 2 * w5 - 2 + 2 * R1 * Complex.I := zeta5_val
  have hw5 : w5 ^ 2 = 5 := by
    dsimp [w5]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hR1 : R1 ^ 2 = 10 + 2 * w5 := by
    dsimp [w5, R1]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hz2 : (8 : ℂ) * ζ ^ 2 = -2 - 2 * w5 + (w5 - 1) * R1 * Complex.I := by
    have hs : ((8 : ℂ) * ζ) ^ 2 = (2 * w5 - 2 + 2 * R1 * Complex.I) ^ 2 := congrArg (· ^ 2) hz
    have hlhs : ((8 : ℂ) * ζ) ^ 2 = 8 * ((8 : ℂ) * ζ ^ 2) := by ring
    have hrhs : (2 * w5 - 2 + 2 * R1 * Complex.I) ^ 2 =
        (2 * w5 - 2) ^ 2 + 4 * R1 ^ 2 * Complex.I ^ 2 + 8 * (w5 - 1) * R1 * Complex.I := by ring
    rw [hlhs, hrhs, Complex.I_sq, hR1] at hs
    exact mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) (by linear_combination hs + 4 * hw5)
  have hpow : ζ ^ 5 = 1 := stdAddChar_pow_d
  have hst : ζ * starRingEnd ℂ ζ = 1 := by simpa [Complex.star_def] using stdAddChar_mul_star 1
  have hz0 : ζ ≠ 0 := fun h => by rw [h] at hst; norm_num at hst
  have hst4 : starRingEnd ℂ ζ = ζ ^ 4 := by
    have hmul : ζ * starRingEnd ℂ ζ = ζ * ζ ^ 4 := by rw [hst, ← pow_succ', hpow]
    exact mul_left_cancel₀ hz0 hmul
  have hst3 : starRingEnd ℂ (ζ ^ 2) = ζ ^ 3 := by
    rw [map_pow, hst4]
    linear_combination (ζ ^ 3) * hpow
  have hcw5 : starRingEnd ℂ w5 = w5 := Complex.conj_ofReal _
  have hcR1 : starRingEnd ℂ R1 = R1 := Complex.conj_ofReal _
  have hz4 : (8 : ℂ) * ζ ^ 4 = -2 + 2 * w5 - 2 * R1 * Complex.I := by
    rw [← hst4]
    have hs := congrArg (starRingEnd ℂ) hz
    have hs' : starRingEnd ℂ ((8 : ℂ) * ζ) = (8 : ℂ) * starRingEnd ℂ ζ := by
      simp only [map_mul, map_ofNat]
    have hrs : starRingEnd ℂ (2 * w5 - 2 + 2 * R1 * Complex.I) = -2 + 2 * w5 - 2 * R1 * Complex.I := by
      simp only [map_add, map_sub, map_mul, map_ofNat, hcw5, hcR1, Complex.conj_I]
      ring
    exact hs'.symm.trans (hs.trans hrs)
  have hz3 : (8 : ℂ) * ζ ^ 3 = -2 - 2 * w5 - (w5 - 1) * R1 * Complex.I := by
    rw [← hst3]
    have hs := congrArg (starRingEnd ℂ) hz2
    have hs' : starRingEnd ℂ ((8 : ℂ) * ζ ^ 2) = (8 : ℂ) * starRingEnd ℂ (ζ ^ 2) := by
      simp only [map_mul, map_ofNat]
    have hrs : starRingEnd ℂ (-2 - 2 * w5 + (w5 - 1) * R1 * Complex.I) = -2 - 2 * w5 - (w5 - 1) * R1 * Complex.I := by
      simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat, hcw5, hcR1, Complex.conj_I]
      ring
    exact hs'.symm.trans (hs.trans hrs)
  interval_cases k
  · simp only [z5, evalF5, evalF4, evalF3, evalF2, evalF1, Int.cast_ofNat, Int.cast_zero,
      zero_mul, add_zero, Complex.ofReal_zero, Complex.ofReal_ofNat, pow_zero, mul_one]
  · simp only [z5, evalF5, evalF4, evalF3, evalF2, evalF1, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
      zero_mul, add_zero, zero_add, pow_one]
    rw [hz]; simp only [w5, R1]; push_cast; ring
  · simp only [z5, evalF5, evalF4, evalF3, evalF2, evalF1, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      Int.cast_zero, zero_mul, add_zero, zero_add]
    rw [hz2]; simp only [w5, R1]; push_cast; ring
  · simp only [z5, evalF5, evalF4, evalF3, evalF2, evalF1, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      Int.cast_zero, zero_mul, add_zero, zero_add]
    rw [hz3]; simp only [w5, R1]; push_cast; ring
  · simp only [z5, evalF5, evalF4, evalF3, evalF2, evalF1, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
      zero_mul, add_zero, zero_add]
    rw [hz4]; simp only [w5, R1]; push_cast; ring

private lemma evalF5_phi5_zero :
    evalF5 (phi5 0) = ((32 * Real.sqrt (10 + 2 * Real.sqrt 5) : ℝ) : ℂ) := by
  simp only [phi5, evalF5, evalF4, evalF3, evalF2, evalF1, Int.cast_ofNat, Int.cast_zero,
    zero_mul, add_zero, zero_add, Complex.ofReal_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]

end FiducialD5Helpers

theorem solution :
    ∃ ψ : ZMod 5 → ℂ,
      (∑ x : ZMod 5, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 5, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 5, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((5 : ℕ) : ℝ) + 1)⁻¹ := by
  let φ : ZMod 5 → ℂ := fun x => evalF5 (phi5 x.val)
  have hnorm5 : evalF4 norm5 = ∑ x : ZMod 5, Complex.normSq (φ x) := by
    dsimp [norm5]
    rw [foldl_range_eval F4.add evalF4 evalF4_add, evalF4_zero, zero_add]
    simp_rw [evalF5_normSq]
    exact (zmod_sum_eq_range (fun i => Complex.normSq (evalF5 (phi5 i)))).symm
  have h0_pos : 0 < Complex.normSq (φ 0) := by
    have hval : (0 : ZMod 5).val = 0 := ZMod.val_zero
    have hφ0 : φ 0 = ((32 * Real.sqrt (10 + 2 * Real.sqrt 5) : ℝ) : ℂ) := by
      dsimp only [φ]
      rw [hval, evalF5_phi5_zero]
    rw [hφ0, Complex.normSq_ofReal]
    positivity
  have hN_pos : 0 < ∑ x : ZMod 5, Complex.normSq (φ x) :=
    lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (φ x)) (Finset.mem_univ (0 : ZMod 5)))
  refine fiducial_of_unnormalized φ 8 (by norm_num) hN_pos fun a b hab => ?_
  have hnot : (a.val == 0 && b.val == 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hab (Prod.ext ((ZMod.val_eq_zero a).mp h.1) ((ZMod.val_eq_zero b).mp h.2))
  have hall := List.all_eq_true.mp check5_ok a.val (List.mem_range.mpr a.val_lt)
  have hpair := List.all_eq_true.mp hall b.val (List.mem_range.mpr b.val_lt)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, check5Pair, beq_iff_eq] at hpair
  set s := (List.range 5).foldl (fun acc x =>
    acc.add (((phi5 x).conj.mul (z5 ((b.val * x) % 5))).mul (phi5 ((x + a.val) % 5)))) F5.zero
  have heval_eq : evalF4 (s.normSq.smul 6) = evalF4 ((norm5.mul norm5).smul 64) := congrArg evalF4 hpair
  have hs_eval : evalF5 s = ∑ x : ZMod 5, star (φ x) * (((8 : ℝ) : ℂ) * ZMod.stdAddChar (b * x) * φ (x + a)) := by
    dsimp [s]
    rw [foldl_range_eval F5.add evalF5 evalF5_add, evalF5_zero, zero_add]
    symm
    rw [← zmod_sum_eq_range (fun x => evalF5 (((phi5 x).conj.mul (z5 ((b.val * x) % 5))).mul (phi5 ((x + a.val) % 5))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [evalF5_mul, evalF5_mul, evalF5_conj, evalF5_z5 (Nat.mod_lt _ (by decide)), ← ZMod.val_add, ← ZMod.val_mul,
      ← stdAddChar_val_pow]
    dsimp only [φ]
    ring
  rw [evalF4_smul, evalF5_normSq, hs_eval, evalF4_smul, evalF4_mul, hnorm5] at heval_eq
  calc (((5 : ℕ) : ℝ) + 1) * Complex.normSq (∑ x : ZMod 5, star (φ x) * (↑(8 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a)))
      = (6 : ℤ) * Complex.normSq (∑ x : ZMod 5, star (φ x) * (↑(8 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a))) := by norm_num
    _ = (64 : ℤ) * ((∑ x : ZMod 5, Complex.normSq (φ x)) * ∑ x : ZMod 5, Complex.normSq (φ x)) := heval_eq
    _ = 8 ^ 2 * (∑ x : ZMod 5, Complex.normSq (φ x)) ^ 2 := by norm_num; ring
