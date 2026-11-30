-- Prove2me | solution 1 for LefebvreVariations.zeta3_over_pi3_not_rational_denominator_le_100000
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T20:09:17.912721+00:00
-- url     : https://prove2.me/submissions/6a10d29d-b60b-4fb7-ab92-d00cab845da3

import Mathlib

/-!
Informal proof. With S = ∑_{n≤200} 1/n^3, u n = 2/(2n-1)^2 and l n = 1/(2n^2-2n+1),
l n - l (n+1) ≤ 1/n^3 ≤ u n - u (n+1). Telescoping from n = 201 gives
S + l 201 - l (201+J) ≤ ζ(3) ≤ S + u 201. With π between the 20-digit Mathlib bounds,
L/10^15 < ζ(3)/π^3 < U/10^15 for L = 38768179602916, U = 38768179605412. A kernel loop checks
that for each 1 ≤ b ≤ 100000 no integer a has b*L ≤ a*10^15 ≤ b*U.
-/

namespace Zeta3Pi3Den

def P (b : ℕ) : Bool :=
  decide (b * 38768179605412 < (b * 38768179602916 + (10^15 - 1)) / 10^15 * 10^15)

def blk (s k : ℕ) : Bool := Nat.rec true (fun i ih => ih && P (s + i + 1)) k

def chk (n : ℕ) : Bool := Nat.rec true (fun j ih => ih && blk (100 * j) 100) n

lemma blk_sound (s k : ℕ) (h : blk s k = true) : ∀ i, i < k → P (s + i + 1) = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have h' : blk s k = true ∧ P (s + k + 1) = true := by
      simpa [blk, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge i k with hb | hb
    · exact ih h'.1 i hb
    · have : i = k := by omega
      subst this; exact h'.2

lemma chk_sound (n : ℕ) (h : chk n = true) : ∀ b, 1 ≤ b → b ≤ 100 * n → P b = true := by
  induction n with
  | zero => intro b h1 h2; omega
  | succ k ih =>
    intro b h1 h2
    have h' : chk k = true ∧ blk (100 * k) 100 = true := by
      simpa [chk, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge b (100 * k + 1) with hb | hb
    · exact ih h'.1 b h1 (by omega)
    · have := blk_sound _ _ h'.2 (b - 100 * k - 1) (by omega)
      have e : 100 * k + (b - 100 * k - 1) + 1 = b := by omega
      rwa [e] at this

lemma chk_all : chk 1000 = true := by decide +kernel

noncomputable def u (m : ℝ) : ℝ := 2 / (2 * m - 1) ^ 2

noncomputable def l (m : ℝ) : ℝ := 1 / (2 * m ^ 2 - 2 * m + 1)

lemma term_le (i : ℕ) : 1 / ((i + 201 : ℕ) : ℝ) ^ 3 ≤ u (201 + i) - u (202 + i) := by
  have hx : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  push_cast
  have e : u (201 + i) - u (202 + i) =
      16 * (201 + i) / ((2 * (201 + i) - 1) ^ 2 * (2 * (202 + i) - 1) ^ 2) := by
    unfold u
    have h1 : (2 * (201 + (i : ℝ)) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
    have h2 : (2 * (202 + (i : ℝ)) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
    rw [div_sub_div _ _ h1 h2]
    congr 1; ring
  have p1 : 0 < (2 * (201 + (i : ℝ)) - 1) := by linarith
  have p2 : 0 < (2 * (202 + (i : ℝ)) - 1) := by linarith
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7]

lemma term_ge (i : ℕ) : l (201 + i) - l (202 + i) ≤ 1 / ((i + 201 : ℕ) : ℝ) ^ 3 := by
  have hx : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  push_cast
  have e : l (201 + i) - l (202 + i) =
      4 * (201 + i) /
        ((2 * (201 + i) ^ 2 - 2 * (201 + i) + 1) * (2 * (202 + i) ^ 2 - 2 * (202 + i) + 1)) := by
    unfold l
    have h1 : (2 * (201 + (i : ℝ)) ^ 2 - 2 * (201 + i) + 1) ≠ 0 := by nlinarith
    have h2 : (2 * (202 + (i : ℝ)) ^ 2 - 2 * (202 + i) + 1) ≠ 0 := by nlinarith
    rw [div_sub_div _ _ h1 h2]
    congr 1; ring
  have p1 : 0 < (2 * (201 + (i : ℝ)) ^ 2 - 2 * (201 + i) + 1) := by nlinarith
  have p2 : 0 < (2 * (202 + (i : ℝ)) ^ 2 - 2 * (202 + i) + 1) := by nlinarith
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7]

lemma partial_le (j : ℕ) :
    ∑ i ∈ Finset.range j, 1 / ((i + 201 : ℕ) : ℝ) ^ 3 ≤ u 201 - u (201 + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have := term_le j
    have e : u (201 + ((j + 1 : ℕ) : ℝ)) = u (202 + j) := by push_cast; ring_nf
    rw [e]
    linarith

lemma partial_ge (j : ℕ) :
    l 201 - l (201 + j) ≤ ∑ i ∈ Finset.range j, 1 / ((i + 201 : ℕ) : ℝ) ^ 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have := term_ge j
    have e : l (201 + ((j + 1 : ℕ) : ℝ)) = l (202 + j) := by push_cast; ring_nf
    rw [e]
    linarith

lemma zeta_bounds :
    (∑ n ∈ Finset.range 201, 1 / (n : ℝ) ^ 3) + (l 201 - l (201 + (10^9 : ℕ))) ≤
      (riemannZeta 3).re ∧
    (riemannZeta 3).re ≤ (∑ n ∈ Finset.range 201, 1 / (n : ℝ) ^ 3) + u 201 := by
  have hz : (riemannZeta 3).re = ∑' n : ℕ, 1 / (n : ℝ) ^ 3 := by
    have := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
    have h2 : ((3 : ℕ) : ℂ) = 3 := by norm_num
    rw [h2] at this
    rw [this]
    rw [Complex.re_tsum]
    · congr 1; ext n
      have : (1 / (n : ℂ) ^ 3) = ((1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    · have := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
      have h3 := Complex.summable_ofReal.mpr this
      refine h3.congr ?_
      intro n; push_cast; rfl
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 201
  rw [hz]
  have hs' : Summable (fun i : ℕ => 1 / ((i + 201 : ℕ) : ℝ) ^ 3) :=
    (summable_nat_add_iff 201).mpr hs
  have hge : l 201 - l (201 + (10^9 : ℕ)) ≤ ∑' i : ℕ, 1 / ((i + 201 : ℕ) : ℝ) ^ 3 :=
    (partial_ge _).trans (hs'.sum_le_tsum _ (fun i _ => by positivity))
  have hle : ∑' i : ℕ, 1 / ((i + 201 : ℕ) : ℝ) ^ 3 ≤ u 201 := by
    apply Real.tsum_le_of_sum_range_le (fun i => by positivity)
    intro j
    have := partial_le j
    have : 0 ≤ u (201 + j) := by unfold u; positivity
    linarith
  constructor <;> linarith

theorem key : ∀ (a b : ℤ), 0 < b → b ≤ 100000 →
    (riemannZeta 3).re / Real.pi ^ 3 ≠ (a : ℝ) / b := by
  intro a b hb hb' h
  obtain ⟨hlo, hhi⟩ := zeta_bounds
  have hS : ((∑ n ∈ Finset.range 201, (1 : ℚ) / (n : ℚ) ^ 3 : ℚ) : ℝ) =
      ∑ n ∈ Finset.range 201, 1 / (n : ℝ) ^ 3 := by push_cast; rfl
  have q1 : (38768179602916 : ℚ) / 10^15 * (314159265358979323847 / 10^20) ^ 3 ≤
      (∑ n ∈ Finset.range 201, (1 : ℚ) / (n : ℚ) ^ 3) +
        (1 / (2 * 201 ^ 2 - 2 * 201 + 1) -
          1 / (2 * (201 + 10^9) ^ 2 - 2 * (201 + 10^9) + 1)) := by
    decide +kernel
  have q2 : (∑ n ∈ Finset.range 201, (1 : ℚ) / (n : ℚ) ^ 3) + 2 / (2 * 201 - 1) ^ 2 ≤
      (38768179605412 : ℚ) / 10^15 * (314159265358979323846 / 10^20) ^ 3 := by
    decide +kernel
  have hl : l 201 - l (201 + (10^9 : ℕ)) = ((1 / (2 * 201 ^ 2 - 2 * 201 + 1) -
      1 / (2 * (201 + 10^9) ^ 2 - 2 * (201 + 10^9) + 1) : ℚ) : ℝ) := by
    unfold l; push_cast; norm_num
  have hu : u 201 = ((2 / (2 * 201 - 1) ^ 2 : ℚ) : ℝ) := by unfold u; norm_num
  have r1 : (38768179602916 : ℝ) / 10^15 * (314159265358979323847 / 10^20) ^ 3 ≤ (riemannZeta 3).re := by
    have := (Rat.cast_le (K := ℝ)).mpr q1
    rw [Rat.cast_add, hS] at this
    rw [hl] at hlo
    push_cast at this hlo ⊢
    linarith
  have r2 : (riemannZeta 3).re ≤ (38768179605412 : ℝ) / 10^15 * (314159265358979323846 / 10^20) ^ 3 := by
    have := (Rat.cast_le (K := ℝ)).mpr q2
    rw [Rat.cast_add, hS] at this
    rw [hu] at hhi
    push_cast at this hhi ⊢
    linarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have p1 : Real.pi ^ 3 < (314159265358979323847 / 10^20 : ℝ) ^ 3 := by
    have := Real.pi_lt_d20
    exact pow_lt_pow_left₀ (by norm_num at this ⊢; linarith) hpi0.le (by norm_num)
  have p2 : (314159265358979323846 / 10^20 : ℝ) ^ 3 < Real.pi ^ 3 := by
    have := Real.pi_gt_d20
    exact pow_lt_pow_left₀ (by norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hp3 : 0 < Real.pi ^ 3 := by positivity
  have e1 : (38768179602916 : ℝ) / 10^15 ≤ (a : ℝ) / b := by
    rw [← h, le_div_iff₀ hp3]
    have := mul_le_mul_of_nonneg_left p1.le (by norm_num : (0 : ℝ) ≤ 38768179602916 / 10^15)
    linarith
  have e2 : (a : ℝ) / b ≤ (38768179605412 : ℝ) / 10^15 := by
    rw [← h, div_le_iff₀ hp3]
    have := mul_le_mul_of_nonneg_left p2.le (by norm_num : (0 : ℝ) ≤ 38768179605412 / 10^15)
    linarith
  rw [div_le_div_iff₀ (by norm_num) hbR] at e1
  rw [div_le_div_iff₀ hbR (by norm_num)] at e2
  have i1 : (38768179602916 : ℤ) * b ≤ a * 10^15 := by
    have : ((38768179602916 * b : ℤ) : ℝ) ≤ ((a * 10^15 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have i2 : a * 10^15 ≤ (38768179605412 : ℤ) * b := by
    have : ((a * 10^15 : ℤ) : ℝ) ≤ ((38768179605412 * b : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  lift b to ℕ using hb.le
  have ha : 0 < a := by
    have : (0 : ℤ) < 38768179602916 * (b : ℤ) := by positivity
    linarith [i1]
  lift a to ℕ using ha.le
  have i1' : 38768179602916 * b ≤ a * 10^15 := by exact_mod_cast i1
  have i2' : a * 10^15 ≤ 38768179605412 * b := by exact_mod_cast i2
  have hP := chk_sound 1000 chk_all b (by exact_mod_cast hb) (by omega)
  simp only [P, decide_eq_true_eq] at hP
  norm_num at hP
  have hd : (b * 38768179602916 + 999999999999999) / 1000000000000000 < a + 1 :=
    (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith)
  omega

end Zeta3Pi3Den

theorem solution (a b : ℤ) (hb : 0 < b) (h : b ≤ 100000) :
    (riemannZeta 3).re / Real.pi ^ 3 ≠ (a : ℝ) / b := Zeta3Pi3Den.key a b hb h
