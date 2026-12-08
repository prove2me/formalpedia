-- Prove2me | solution 1 for HKOT23.FiniteDecoder.rational_projector_division
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T18:59:41.664962+00:00
-- url     : https://prove2.me/submissions/5c925345-9cc6-4179-ac5f-e06abf0256e9

import Mathlib

set_option autoImplicit false
set_option linter.all false

namespace HKOT23.FiniteDecoder

def chopNumerator (f denominator : ℕ) (a : ℤ) : ℤ :=
  if a < 0 then -((2 : ℤ)^f * (-a) / denominator) else (2 : ℤ)^f * a / denominator

theorem chopNumerator_eq (f denominator : ℕ) (hd : 0 < denominator) (a : ℤ) :
    let x := (a : ℝ) / denominator
    chopNumerator f denominator a =
      if x < 0 then -⌊(2 : ℝ)^f * (-x)⌋ else ⌊(2 : ℝ)^f * x⌋ := by
  intro x
  have hdR : 0 < (denominator : ℝ) := by exact_mod_cast hd
  have hf (v : ℤ) :
      ⌊(2 : ℝ)^f * ((v : ℝ) / denominator)⌋ = (2 : ℤ)^f * v / denominator := by
    rw [← mul_div_assoc, Int.floor_div_natCast]
    have E : (2 : ℝ)^f * (v:ℝ) = (((2:ℤ)^f * v : ℤ):ℝ) := by push_cast; rfl
    rw [E, Int.floor_intCast]
  have hx : x < 0 ↔ a < 0 := by
    change (a : ℝ) / denominator < 0 ↔ a < 0
    rw [div_lt_iff₀ hdR,zero_mul,Int.cast_lt_zero]
  have hneg : -x = ((-a : ℤ) : ℝ) / denominator := by simp [x, neg_div]
  unfold chopNumerator
  by_cases h : a < 0
  · rw [if_pos h, if_pos (hx.mpr h), hneg, hf]
  · rw [if_neg h, if_neg (fun H => h (hx.mp H)), hf]

def projectorNumeratorRe (real imag : ℤ) (real' imag' : ℤ) : ℤ :=
  real * real' + imag * imag'

def projectorNumeratorIm (real imag : ℤ) (real' imag' : ℤ) : ℤ :=
  imag * real' - real * imag'

theorem projectorNumerator_quotients (denominator : ℕ) (hd : 0 < denominator)
    (a b c d : ℤ) :
    let u : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I) / (denominator : ℂ)
    let v : ℂ := ((c : ℂ) + (d : ℂ) * Complex.I) / (denominator : ℂ)
    (u * star v).re = (projectorNumeratorRe a b c d : ℝ) / (denominator^2 : ℕ) ∧
    (u * star v).im = (projectorNumeratorIm a b c d : ℝ) / (denominator^2 : ℕ) := by
  intro u v
  have hn : (denominator : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    u, v, Complex.div_natCast_re, Complex.div_natCast_im, projectorNumeratorRe, projectorNumeratorIm,
    Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
  push_cast
  constructor <;> field_simp [hn] <;> ring

theorem chopNumerator_neg (f denominator : ℕ) (a : ℤ) :
    chopNumerator f denominator (-a) = -chopNumerator f denominator a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have H : ¬ -a < 0 := by omega
    simp only [chopNumerator, if_pos ha, if_neg H, neg_neg]
  · subst a
    simp [chopNumerator]
  · have H : -a < 0 := by omega
    simp only [chopNumerator, if_pos H, if_neg ha.not_gt, neg_neg]

theorem exact_projector_rounding {d : ℕ} (f denominator : ℕ) (hd : 0 < denominator)
    (re im : Fin d → ℤ) :
    let x (i : Fin d) : ℂ := ((re i : ℂ) + (im i : ℂ)*Complex.I)/(denominator : ℂ)
    let chop (a : ℝ) : ℤ := if a < 0 then -⌊(2:ℝ)^f*(-a)⌋ else ⌊(2:ℝ)^f*a⌋
    let R (i j : Fin d) := chopNumerator f (denominator^2)
      (projectorNumeratorRe (re i) (im i) (re j) (im j))
    let S (i j : Fin d) := chopNumerator f (denominator^2)
      (projectorNumeratorIm (re i) (im i) (re j) (im j))
    (∀ i j, R i j = chop (x i * star (x j)).re ∧
      S i j = chop (x i * star (x j)).im) ∧
    (∀ i j, R i j = R j i) ∧ (∀ i j, S i j = -S j i) := by
  intro x chop R S
  have E (i j : Fin d) := projectorNumerator_quotients denominator hd (re i) (im i) (re j) (im j)
  refine ⟨?_,?_,?_⟩
  · intro i j
    have Hre : (x i * star (x j)).re =
        (projectorNumeratorRe (re i) (im i) (re j) (im j) : ℝ) / (denominator^2 : ℕ) :=
      (E i j).1
    have Him : (x i * star (x j)).im =
        (projectorNumeratorIm (re i) (im i) (re j) (im j) : ℝ) / (denominator^2 : ℕ) :=
      (E i j).2
    rw [Hre,Him]
    exact ⟨chopNumerator_eq f _ (pow_pos hd 2) _,chopNumerator_eq f _ (pow_pos hd 2) _⟩
  · intro i j
    unfold R
    congr 1
    unfold projectorNumeratorRe
    ring
  · intro i j
    have H : projectorNumeratorIm (re i) (im i) (re j) (im j) =
        -(projectorNumeratorIm (re j) (im j) (re i) (im i)) := by
      unfold projectorNumeratorIm
      ring
    unfold S
    rw [H, chopNumerator_neg]

end HKOT23.FiniteDecoder

open HKOT23.FiniteDecoder

theorem solution {d : ℕ} (f denominator : ℕ) (hd : 0 < denominator)
    (re im : Fin d → ℤ) :
    let x (i : Fin d) : ℂ := ((re i : ℂ) + (im i : ℂ)*Complex.I)/(denominator : ℂ)
    let chop (a : ℝ) : ℤ := if a < 0 then -⌊(2:ℝ)^f*(-a)⌋ else ⌊(2:ℝ)^f*a⌋
    let divRound (a : ℤ) := if a < 0 then -((2 : ℤ)^f * (-a) / ((denominator^2 : ℕ) : ℤ))
      else (2 : ℤ)^f * a / ((denominator^2 : ℕ) : ℤ)
    let R (i j : Fin d) := divRound (re i * re j + im i * im j)
    let S (i j : Fin d) := divRound (im i * re j - re i * im j)
    (∀ i j, R i j = chop (x i * star (x j)).re ∧
      S i j = chop (x i * star (x j)).im) ∧
    (∀ i j, R i j = R j i) ∧ (∀ i j, S i j = -S j i) := by
  exact exact_projector_rounding f denominator hd re im
