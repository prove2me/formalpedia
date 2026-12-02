-- Prove2me | solution 1 for LefebvreVariations.fiducial_d6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:04:10.945328+00:00
-- url     : https://prove2.me/submissions/84151526-67f9-43e5-b449-3bd8b4528b12

import Mathlib

set_option autoImplicit false

section FiducialD6Helpers

private structure H1 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private structure H2 where
  a : H1
  b : H1
  deriving DecidableEq

private structure H3 where
  a : H2
  b : H2
  deriving DecidableEq

private structure H4 where
  a : H3
  b : H3
  deriving DecidableEq

private structure H5 where
  a : H4
  b : H4
  deriving DecidableEq

private def H1.add (x y : H1) : H1 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
private def H1.sub (x y : H1) : H1 := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
private def H1.neg (x : H1) : H1 := ⟨-x.a, -x.b, -x.c⟩
private def H1.smul (k : ℤ) (x : H1) : H1 := ⟨k * x.a, k * x.b, k * x.c⟩
private def H1.mul (x y : H1) : H1 :=
  let c0 := x.a * y.a
  let c1 := x.a * y.b + x.b * y.a
  let c2 := x.a * y.c + x.b * y.b + x.c * y.a
  let c3 := x.b * y.c + x.c * y.b
  let c4 := x.c * y.c
  ⟨c0 + 2 * c3, c1 + 6 * c3 + 2 * c4, c2 + 6 * c4⟩

private def H2.add (x y : H2) : H2 := ⟨x.a.add y.a, x.b.add y.b⟩
private def H2.sub (x y : H2) : H2 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def H2.neg (x : H2) : H2 := ⟨x.a.neg, x.b.neg⟩
private def H2.smul (k : ℤ) (x : H2) : H2 := ⟨x.a.smul k, x.b.smul k⟩
private def H2.mulW3 (x : H2) : H2 := ⟨x.b.smul 3, x.a⟩
private def H2.mul (x y : H2) : H2 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (p2.smul 3), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩

private def H3.add (x y : H3) : H3 := ⟨x.a.add y.a, x.b.add y.b⟩
private def H3.sub (x y : H3) : H3 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def H3.neg (x : H3) : H3 := ⟨x.a.neg, x.b.neg⟩
private def H3.smul (k : ℤ) (x : H3) : H3 := ⟨x.a.smul k, x.b.smul k⟩
private def H3.mulW3 (x : H3) : H3 := ⟨x.a.mulW3, x.b.mulW3⟩
private def H3.mul (x y : H3) : H3 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add (p2.smul 7), ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def H3.mulD4 (x : H3) : H3 :=
  ⟨(x.b.mulW3.smul 14).sub (x.a.smul 6), (x.a.mulW3.smul 2).sub (x.b.smul 6)⟩

private def H4.zero : H4 :=
  ⟨⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩, ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩⟩,
   ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩, ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩⟩⟩
private def H4.add (x y : H4) : H4 := ⟨x.a.add y.a, x.b.add y.b⟩
private def H4.sub (x y : H4) : H4 := ⟨x.a.sub y.a, x.b.sub y.b⟩
private def H4.neg (x : H4) : H4 := ⟨x.a.neg, x.b.neg⟩
private def H4.smul (k : ℤ) (x : H4) : H4 := ⟨x.a.smul k, x.b.smul k⟩
private def H4.mulW3 (x : H4) : H4 := ⟨x.a.mulW3, x.b.mulW3⟩
private def H4.mul (x y : H4) : H4 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.add p2.mulD4, ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩

private def H5.zero : H5 := ⟨H4.zero, H4.zero⟩
private def H5.add (x y : H5) : H5 := ⟨x.a.add y.a, x.b.add y.b⟩
private def H5.conj (x : H5) : H5 := ⟨x.a, x.b.neg⟩
private def H5.mul (x y : H5) : H5 :=
  let p1 := x.a.mul y.a; let p2 := x.b.mul y.b
  ⟨p1.sub p2, ((x.a.add x.b).mul (y.a.add y.b)).sub (p1.add p2)⟩
private def H5.normSq (x : H5) : H4 := (x.a.mul x.a).add (x.b.mul x.b)
private def H5.mulZ6 (k : ℕ) (x : H5) : H5 :=
  match k with
  | 0 => ⟨x.a.smul 2, x.b.smul 2⟩
  | 1 => ⟨x.a.sub x.b.mulW3, x.b.add x.a.mulW3⟩
  | 2 => ⟨x.a.neg.sub x.b.mulW3, x.a.mulW3.sub x.b⟩
  | 3 => ⟨x.a.neg.smul 2, x.b.neg.smul 2⟩
  | 4 => ⟨x.b.mulW3.sub x.a, (x.b.add x.a.mulW3).neg⟩
  | _ => ⟨x.a.add x.b.mulW3, x.b.sub x.a.mulW3⟩

private def phi6 : ℕ → H5
  | 0 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-8 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(14 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-4 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(8 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(-14 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-4 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(-2 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 1 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(16 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(16 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 2 => ⟨⟨⟨⟨⟨(-32 : ℤ), (-18 : ℤ), (8 : ℤ)⟩, ⟨(-24 : ℤ), (-10 : ℤ), (6 : ℤ)⟩⟩, ⟨⟨(8 : ℤ), (2 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (2 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(-8 : ℤ), (-1 : ℤ), (2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (2 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(-8 : ℤ), (6 : ℤ), (2 : ℤ)⟩, ⟨(-16 : ℤ), (-2 : ℤ), (4 : ℤ)⟩⟩, ⟨⟨(16 : ℤ), (-2 : ℤ), (-4 : ℤ)⟩, ⟨(8 : ℤ), (-2 : ℤ), (-2 : ℤ)⟩⟩⟩, ⟨⟨⟨(-16 : ℤ), (-2 : ℤ), (4 : ℤ)⟩, ⟨(-8 : ℤ), (-1 : ℤ), (2 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (-1 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 3 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-8 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(-8 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(14 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(14 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(6 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(2 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-4 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(-4 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | 4 => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(16 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(-16 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩
  | _ => ⟨⟨⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(8 : ℤ), (8 : ℤ), (-2 : ℤ)⟩⟩, ⟨⟨(8 : ℤ), (-4 : ℤ), (-2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩, ⟨⟨⟨(-8 : ℤ), (-1 : ℤ), (2 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (-1 : ℤ), (0 : ℤ)⟩⟩⟩⟩, ⟨⟨⟨⟨(40 : ℤ), (12 : ℤ), (-10 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(-8 : ℤ), (0 : ℤ), (2 : ℤ)⟩⟩⟩, ⟨⟨⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩, ⟨(8 : ℤ), (1 : ℤ), (-2 : ℤ)⟩⟩, ⟨⟨(0 : ℤ), (-1 : ℤ), (0 : ℤ)⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ)⟩⟩⟩⟩⟩

private def norm6 : H4 :=
  (List.range 6).foldl (fun acc x => acc.add (phi6 x).normSq) H4.zero

private def check6Pair (a b : ℕ) : Bool :=
  let rhs := (norm6.mul norm6).smul 4
  let s := (List.range 6).foldl (fun acc x =>
    acc.add (H5.mulZ6 ((b * x) % 6) ((phi6 x).conj.mul (phi6 ((x + a) % 6))))) H5.zero
  s.normSq.smul 7 == rhs

private def check6All : Bool :=
  (List.range 6).all fun a => (List.range 6).all fun b =>
    if a == 0 && b == 0 then true else check6Pair a b

private lemma check6_ok : check6All = true := by decide +kernel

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

private lemma exists_r1 : ∃ r1 : ℝ, r1 ^ 3 = 6 * r1 + 2 := by
  let f : ℝ → ℝ := fun t => t ^ 3 - 6 * t - 2
  have hcont : ContinuousOn f (Set.Icc 2 3) := by fun_prop
  have h2 : f 2 = -6 := by dsimp [f]; norm_num
  have h3 : f 3 = 7 := by dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 2) (f 3) := ⟨by rw [h2]; norm_num, by rw [h3]; norm_num⟩
  obtain ⟨r1, _, hr1⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont hmem
  exact ⟨r1, by dsimp [f] at hr1; linarith⟩

private lemma zeta6_val :
    (2 : ℂ) * ZMod.stdAddChar (1 : ZMod 6) = 1 + (Real.sqrt 3 : ℂ) * Complex.I := by
  have h1 : ZMod.stdAddChar (1 : ZMod 6) = Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (6 : ℕ)) :=
    ZMod.stdAddChar_coe (N := 6) 1
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private noncomputable def evalH1 (r1 : ℝ) (x : H1) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * r1 + (x.c : ℝ) * r1 ^ 2
private noncomputable def evalH2 (r1 : ℝ) (x : H2) : ℝ :=
  evalH1 r1 x.a + evalH1 r1 x.b * Real.sqrt 3
private noncomputable def evalH3 (r1 : ℝ) (x : H3) : ℝ :=
  evalH2 r1 x.a + evalH2 r1 x.b * Real.sqrt 7
private noncomputable def evalH4 (r1 : ℝ) (x : H4) : ℝ :=
  evalH3 r1 x.a + evalH3 r1 x.b * Real.sqrt (2 * Real.sqrt 3 * Real.sqrt 7 - 6)
private noncomputable def evalH5 (r1 : ℝ) (x : H5) : ℂ :=
  (evalH4 r1 x.a : ℂ) + (evalH4 r1 x.b : ℂ) * Complex.I

private lemma evalH1_add (r1 : ℝ) (x y : H1) : evalH1 r1 (x.add y) = evalH1 r1 x + evalH1 r1 y := by
  simp only [evalH1, H1.add, Int.cast_add]; ring
private lemma evalH1_sub (r1 : ℝ) (x y : H1) : evalH1 r1 (x.sub y) = evalH1 r1 x - evalH1 r1 y := by
  simp only [evalH1, H1.sub, Int.cast_sub]; ring
private lemma evalH1_neg (r1 : ℝ) (x : H1) : evalH1 r1 x.neg = -evalH1 r1 x := by
  simp only [evalH1, H1.neg, Int.cast_neg]; ring
private lemma evalH1_smul (r1 : ℝ) (k : ℤ) (x : H1) : evalH1 r1 (x.smul k) = (k : ℝ) * evalH1 r1 x := by
  simp only [evalH1, H1.smul, Int.cast_mul]; ring
private lemma evalH1_mul {r1 : ℝ} (hr1 : r1 ^ 3 = 6 * r1 + 2) (x y : H1) :
    evalH1 r1 (x.mul y) = evalH1 r1 x * evalH1 r1 y := by
  have hr4 : r1 ^ 4 = 6 * r1 ^ 2 + 2 * r1 := by calc r1 ^ 4 = r1 ^ 3 * r1 := by ring
    _ = (6 * r1 + 2) * r1 := by rw [hr1]
    _ = 6 * r1 ^ 2 + 2 * r1 := by ring
  simp only [evalH1, H1.mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((x.b : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.b : ℝ)) * hr1 -
    ((x.c : ℝ) * (y.c : ℝ)) * hr4

private lemma evalH2_add (r1 : ℝ) (x y : H2) : evalH2 r1 (x.add y) = evalH2 r1 x + evalH2 r1 y := by
  simp only [evalH2, H2.add, evalH1_add]; ring
private lemma evalH2_sub (r1 : ℝ) (x y : H2) : evalH2 r1 (x.sub y) = evalH2 r1 x - evalH2 r1 y := by
  simp only [evalH2, H2.sub, evalH1_sub]; ring
private lemma evalH2_neg (r1 : ℝ) (x : H2) : evalH2 r1 x.neg = -evalH2 r1 x := by
  simp only [evalH2, H2.neg, evalH1_neg]; ring
private lemma evalH2_smul (r1 : ℝ) (k : ℤ) (x : H2) : evalH2 r1 (x.smul k) = (k : ℝ) * evalH2 r1 x := by
  simp only [evalH2, H2.smul, evalH1_smul]; ring
private lemma evalH2_mulW3 (r1 : ℝ) (x : H2) : evalH2 r1 x.mulW3 = evalH2 r1 x * Real.sqrt 3 := by
  have hw3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [evalH2, H2.mulW3, evalH1_smul, Int.cast_ofNat]
  linear_combination -(evalH1 r1 x.b) * hw3
private lemma evalH2_mul {r1 : ℝ} (hr1 : r1 ^ 3 = 6 * r1 + 2) (x y : H2) :
    evalH2 r1 (x.mul y) = evalH2 r1 x * evalH2 r1 y := by
  have hw3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [evalH2, H2.mul, evalH1_add, evalH1_sub, evalH1_smul, evalH1_mul hr1, Int.cast_ofNat]
  linear_combination -(evalH1 r1 x.b * evalH1 r1 y.b) * hw3

private lemma evalH3_add (r1 : ℝ) (x y : H3) : evalH3 r1 (x.add y) = evalH3 r1 x + evalH3 r1 y := by
  simp only [evalH3, H3.add, evalH2_add]; ring
private lemma evalH3_sub (r1 : ℝ) (x y : H3) : evalH3 r1 (x.sub y) = evalH3 r1 x - evalH3 r1 y := by
  simp only [evalH3, H3.sub, evalH2_sub]; ring
private lemma evalH3_neg (r1 : ℝ) (x : H3) : evalH3 r1 x.neg = -evalH3 r1 x := by
  simp only [evalH3, H3.neg, evalH2_neg]; ring
private lemma evalH3_smul (r1 : ℝ) (k : ℤ) (x : H3) : evalH3 r1 (x.smul k) = (k : ℝ) * evalH3 r1 x := by
  simp only [evalH3, H3.smul, evalH2_smul]; ring
private lemma evalH3_mulW3 (r1 : ℝ) (x : H3) : evalH3 r1 x.mulW3 = evalH3 r1 x * Real.sqrt 3 := by
  simp only [evalH3, H3.mulW3, evalH2_mulW3]; ring
private lemma evalH3_mul {r1 : ℝ} (hr1 : r1 ^ 3 = 6 * r1 + 2) (x y : H3) :
    evalH3 r1 (x.mul y) = evalH3 r1 x * evalH3 r1 y := by
  have hw7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  simp only [evalH3, H3.mul, evalH2_add, evalH2_sub, evalH2_smul, evalH2_mul hr1, Int.cast_ofNat]
  linear_combination -(evalH2 r1 x.b * evalH2 r1 y.b) * hw7
private lemma evalH3_mulD4 (r1 : ℝ) (x : H3) :
    evalH3 r1 x.mulD4 = evalH3 r1 x * (2 * Real.sqrt 3 * Real.sqrt 7 - 6) := by
  have hw7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  simp only [evalH3, H3.mulD4, evalH2_sub, evalH2_smul, evalH2_mulW3, Int.cast_ofNat]
  linear_combination -2 * Real.sqrt 3 * evalH2 r1 x.b * hw7

private lemma evalH4_zero (r1 : ℝ) : evalH4 r1 H4.zero = 0 := by
  simp [evalH4, H4.zero, evalH3, evalH2, evalH1]
private lemma evalH4_add (r1 : ℝ) (x y : H4) : evalH4 r1 (x.add y) = evalH4 r1 x + evalH4 r1 y := by
  simp only [evalH4, H4.add, evalH3_add]; ring
private lemma evalH4_sub (r1 : ℝ) (x y : H4) : evalH4 r1 (x.sub y) = evalH4 r1 x - evalH4 r1 y := by
  simp only [evalH4, H4.sub, evalH3_sub]; ring
private lemma evalH4_neg (r1 : ℝ) (x : H4) : evalH4 r1 x.neg = -evalH4 r1 x := by
  simp only [evalH4, H4.neg, evalH3_neg]; ring
private lemma evalH4_smul (r1 : ℝ) (k : ℤ) (x : H4) : evalH4 r1 (x.smul k) = (k : ℝ) * evalH4 r1 x := by
  simp only [evalH4, H4.smul, evalH3_smul]; ring
private lemma evalH4_mulW3 (r1 : ℝ) (x : H4) : evalH4 r1 x.mulW3 = evalH4 r1 x * Real.sqrt 3 := by
  simp only [evalH4, H4.mulW3, evalH3_mulW3]; ring
private lemma evalH4_mul {r1 : ℝ} (hr1 : r1 ^ 3 = 6 * r1 + 2) (x y : H4) :
    evalH4 r1 (x.mul y) = evalH4 r1 x * evalH4 r1 y := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hprod_sq : (2 * Real.sqrt 3 * Real.sqrt 7) ^ 2 = 84 := by
    calc (2 * Real.sqrt 3 * Real.sqrt 7) ^ 2 = 4 * Real.sqrt 3 ^ 2 * Real.sqrt 7 ^ 2 := by ring
      _ = 84 := by rw [h3, h7]; norm_num
  have hprod_nn : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt 7 := by positivity
  have hd4_nn : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt 7 - 6 := by nlinarith
  have hs2 : Real.sqrt (2 * Real.sqrt 3 * Real.sqrt 7 - 6) ^ 2 = 2 * Real.sqrt 3 * Real.sqrt 7 - 6 :=
    Real.sq_sqrt hd4_nn
  simp only [evalH4, H4.mul, evalH3_add, evalH3_sub, evalH3_mul hr1, evalH3_mulD4]
  linear_combination -(evalH3 r1 x.b * evalH3 r1 y.b) * hs2

private lemma evalH5_zero (r1 : ℝ) : evalH5 r1 H5.zero = 0 := by simp [evalH5, H5.zero, evalH4_zero]
private lemma evalH5_add (r1 : ℝ) (x y : H5) : evalH5 r1 (x.add y) = evalH5 r1 x + evalH5 r1 y := by
  simp only [evalH5, H5.add, evalH4_add, Complex.ofReal_add]; ring
private lemma evalH5_conj (r1 : ℝ) (x : H5) : evalH5 r1 x.conj = starRingEnd ℂ (evalH5 r1 x) := by
  simp only [evalH5, H5.conj, evalH4_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring
private lemma evalH5_mul {r1 : ℝ} (hr1 : r1 ^ 3 = 6 * r1 + 2) (x y : H5) :
    evalH5 r1 (x.mul y) = evalH5 r1 x * evalH5 r1 y := by
  simp only [evalH5, H5.mul, evalH4_add, evalH4_sub, evalH4_mul hr1, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination -(evalH4 r1 x.b : ℂ) * (evalH4 r1 y.b : ℂ) * Complex.I_sq
private lemma evalH5_normSq {r1 : ℝ} (hr1 : r1 ^ 3 = 6 * r1 + 2) (x : H5) :
    evalH4 r1 x.normSq = Complex.normSq (evalH5 r1 x) := by
  have hre : (evalH5 r1 x).re = evalH4 r1 x.a := by simp [evalH5]
  have him : (evalH5 r1 x).im = evalH4 r1 x.b := by simp [evalH5]
  rw [Complex.normSq_apply, hre, him, H5.normSq, evalH4_add, evalH4_mul hr1, evalH4_mul hr1]

private lemma evalH5_mulZ6 {k : ℕ} (hk : k < 6) (r1 : ℝ) (x : H5) :
    evalH5 r1 (H5.mulZ6 k x) = ((2 : ℂ) * (ZMod.stdAddChar (1 : ZMod 6)) ^ k) * evalH5 r1 x := by
  set ζ := ZMod.stdAddChar (1 : ZMod 6)
  have hz : (2 : ℂ) * ζ = 1 + (Real.sqrt 3 : ℂ) * Complex.I := zeta6_val
  have hw3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpow2 : (2 : ℂ) * ζ ^ 2 = -1 + (Real.sqrt 3 : ℂ) * Complex.I := by
    have hs : ((2 : ℂ) * ζ) ^ 2 = (1 + (Real.sqrt 3 : ℂ) * Complex.I) ^ 2 := congrArg (· ^ 2) hz
    have h4 : ((2 : ℂ) * ζ) ^ 2 = 2 * ((2 : ℂ) * ζ ^ 2) := by ring
    have hr : (1 + (Real.sqrt 3 : ℂ) * Complex.I) ^ 2 =
        1 + 2 * (Real.sqrt 3 : ℂ) * Complex.I + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    rw [h4, hr, hw3, hI2] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hs)
  have hpow3 : (2 : ℂ) * ζ ^ 3 = -2 := by
    have hs : ((2 : ℂ) * ζ) * ((2 : ℂ) * ζ ^ 2) = 2 * ((2 : ℂ) * ζ ^ 3) := by ring
    rw [hz, hpow2] at hs
    have hr : (1 + (Real.sqrt 3 : ℂ) * Complex.I) * (-1 + (Real.sqrt 3 : ℂ) * Complex.I) =
        -1 + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    rw [hr, hw3, hI2] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination -hs)
  have hpow4 : (2 : ℂ) * ζ ^ 4 = -1 - (Real.sqrt 3 : ℂ) * Complex.I := by
    have hs : 2 * ((2 : ℂ) * ζ ^ 4) = ((2 : ℂ) * ζ ^ 3) * ((2 : ℂ) * ζ) := by ring
    rw [hpow3, hz] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hs)
  have hpow5 : (2 : ℂ) * ζ ^ 5 = 1 - (Real.sqrt 3 : ℂ) * Complex.I := by
    have hs : 2 * ((2 : ℂ) * ζ ^ 5) = ((2 : ℂ) * ζ ^ 3) * ((2 : ℂ) * ζ ^ 2) := by ring
    rw [hpow3, hpow2] at hs
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hs)
  interval_cases k
  · simp only [H5.mulZ6, evalH5, evalH4_smul, Int.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
      pow_zero, mul_one]; ring
  · simp only [H5.mulZ6, evalH5, evalH4_sub, evalH4_add, evalH4_mulW3, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, pow_one]
    rw [hz]
    linear_combination -(evalH4 r1 x.b : ℂ) * (Real.sqrt 3 : ℂ) * hI2
  · simp only [H5.mulZ6, evalH5, evalH4_sub, evalH4_neg, evalH4_mulW3, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_mul]
    rw [hpow2]
    linear_combination -(evalH4 r1 x.b : ℂ) * (Real.sqrt 3 : ℂ) * hI2
  · simp only [H5.mulZ6, evalH5, evalH4_smul, evalH4_neg, Int.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [hpow3]; ring
  · simp only [H5.mulZ6, evalH5, evalH4_sub, evalH4_neg, evalH4_add, evalH4_mulW3, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hpow4]
    linear_combination (evalH4 r1 x.b : ℂ) * (Real.sqrt 3 : ℂ) * hI2
  · simp only [H5.mulZ6, evalH5, evalH4_add, evalH4_sub, evalH4_mulW3, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    rw [hpow5]
    linear_combination (evalH4 r1 x.b : ℂ) * (Real.sqrt 3 : ℂ) * hI2

private lemma evalH5_phi6_one (r1 : ℝ) :
    evalH5 r1 (phi6 1) = ((16 * Real.sqrt 7 * (Real.sqrt 3 + 1) : ℝ) : ℂ) := by
  simp only [evalH5, evalH4, evalH3, evalH2, evalH1, phi6, Int.cast_zero, Int.cast_ofNat,
    zero_mul, add_zero, zero_add, Complex.ofReal_zero]
  push_cast
  ring

end FiducialD6Helpers

theorem solution :
    ∃ ψ : ZMod 6 → ℂ,
      (∑ x : ZMod 6, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 6, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 6, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((6 : ℕ) : ℝ) + 1)⁻¹ := by
  obtain ⟨r1, hr1⟩ := exists_r1
  let φ : ZMod 6 → ℂ := fun x => evalH5 r1 (phi6 x.val)
  have hnorm6 : evalH4 r1 norm6 = ∑ x : ZMod 6, Complex.normSq (φ x) := by
    dsimp [norm6]
    rw [foldl_range_eval H4.add (evalH4 r1) (evalH4_add r1), evalH4_zero, zero_add]
    simp_rw [evalH5_normSq hr1]
    exact (zmod_sum_eq_range (fun i => Complex.normSq (evalH5 r1 (phi6 i)))).symm
  have h1_pos : 0 < Complex.normSq (φ 1) := by
    have hval1 : (1 : ZMod 6).val = 1 := rfl
    dsimp only [φ]
    rw [hval1, evalH5_phi6_one, Complex.normSq_ofReal]
    have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hN_pos : 0 < ∑ x : ZMod 6, Complex.normSq (φ x) :=
    lt_of_lt_of_le h1_pos (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (φ x)) (Finset.mem_univ (1 : ZMod 6)))
  refine fiducial_of_unnormalized φ 2 (by norm_num) hN_pos fun a b hab => ?_
  have hnot : (a.val == 0 && b.val == 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hab (Prod.ext ((ZMod.val_eq_zero a).mp h.1) ((ZMod.val_eq_zero b).mp h.2))
  have hall := List.all_eq_true.mp check6_ok a.val (List.mem_range.mpr a.val_lt)
  have hpair := List.all_eq_true.mp hall b.val (List.mem_range.mpr b.val_lt)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, check6Pair, beq_iff_eq] at hpair
  set s := (List.range 6).foldl (fun acc x =>
    acc.add (H5.mulZ6 ((b.val * x) % 6) ((phi6 x).conj.mul (phi6 ((x + a.val) % 6))))) H5.zero
  have heval_eq : evalH4 r1 (s.normSq.smul 7) = evalH4 r1 ((norm6.mul norm6).smul 4) := congrArg (evalH4 r1) hpair
  have hs_eval : evalH5 r1 s = ∑ x : ZMod 6, star (φ x) * (((2 : ℝ) : ℂ) * ZMod.stdAddChar (b * x) * φ (x + a)) := by
    dsimp [s]
    rw [foldl_range_eval H5.add (evalH5 r1) (evalH5_add r1), evalH5_zero, zero_add]
    symm
    rw [← zmod_sum_eq_range (fun x => evalH5 r1 (H5.mulZ6 ((b.val * x) % 6) ((phi6 x).conj.mul (phi6 ((x + a.val) % 6)))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [evalH5_mulZ6 (Nat.mod_lt _ (by decide)), evalH5_mul hr1, evalH5_conj, ← ZMod.val_add, ← ZMod.val_mul,
      ← stdAddChar_val_pow]
    dsimp only [φ]
    ring
  rw [evalH4_smul, evalH5_normSq hr1, hs_eval, evalH4_smul, evalH4_mul hr1, hnorm6] at heval_eq
  calc (((6 : ℕ) : ℝ) + 1) * Complex.normSq (∑ x : ZMod 6, star (φ x) * (↑(2 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a)))
      = (7 : ℤ) * Complex.normSq (∑ x : ZMod 6, star (φ x) * (↑(2 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a))) := by norm_num
    _ = (4 : ℤ) * ((∑ x : ZMod 6, Complex.normSq (φ x)) * ∑ x : ZMod 6, Complex.normSq (φ x)) := heval_eq
    _ = 2 ^ 2 * (∑ x : ZMod 6, Complex.normSq (φ x)) ^ 2 := by norm_num; ring
