-- Prove2me | solution 1 for Chemla2026.cutoff_props
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:45:02.882865+00:00
-- url     : https://prove2.me/submissions/a709c4c9-c736-45f6-b35f-1cf56effc0b9

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

open Chemla2026

namespace ChemlaCutoffAux

open intervalIntegral

lemma integ (n : ℕ) : IntervalIntegrable (fun t : ℝ => t ^ n / (1 + t)) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  linarith [ht.1]

lemma I_succ (k : ℕ) : I (k + 1) = ∫ t in (0:ℝ)..1, t ^ k / (1 + t) := by
  simp [I]

lemma I_rec (k : ℕ) : I (k + 1) + I (k + 2) = 1 / ((k : ℝ) + 1) := by
  rw [I_succ, show k + 2 = (k + 1) + 1 by ring, I_succ, ← integral_add (integ k) (integ (k + 1))]
  have h : ∀ t ∈ Set.uIcc (0:ℝ) 1, t ^ k / (1 + t) + t ^ (k + 1) / (1 + t) = t ^ k := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have : (1 + t) ≠ 0 := by linarith [ht.1]
    field_simp
    ring
  rw [integral_congr h, integral_pow]
  simp

lemma I_pos (k : ℕ) : 0 < I (k + 1) := by
  rw [I_succ]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (integ k)
  · intro t ht
    obtain ⟨h0, _⟩ := ht
    exact div_pos (pow_pos h0 k) (by linarith)
  · norm_num

lemma I_dec (k : ℕ) : I (k + 2) < I (k + 1) := by
  have h : 0 < ∫ t in (0:ℝ)..1, (t ^ k / (1 + t) - t ^ (k + 1) / (1 + t)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on ((integ k).sub (integ (k + 1)))
    · intro t ht
      obtain ⟨h0, h1⟩ := ht
      have h2 : 0 < 1 + t := by linarith
      rw [← sub_div]
      apply div_pos _ h2
      rw [pow_succ]
      have := pow_pos h0 k
      nlinarith
    · norm_num
  rw [integral_sub (integ k) (integ (k + 1))] at h
  rw [show k + 2 = (k + 1) + 1 by ring, I_succ, I_succ]
  linarith

lemma I_fourth (k : ℕ) :
    15 / ((k : ℝ) + 1) - 11 / ((k : ℝ) + 2) + 5 / ((k : ℝ) + 3) - 1 / ((k : ℝ) + 4) ≤ 16 * I (k + 1) := by
  have hp : IntervalIntegrable (fun t : ℝ => 15 * t ^ k - 11 * t ^ (k + 1) + 5 * t ^ (k + 2) - t ^ (k + 3))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have h : 0 ≤ ∫ t in (0:ℝ)..1, (16 * (t ^ k / (1 + t)) -
      (15 * t ^ k - 11 * t ^ (k + 1) + 5 * t ^ (k + 2) - t ^ (k + 3))) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    obtain ⟨h0, _⟩ := ht
    have h2 : 0 < 1 + t := by linarith
    have e : 16 * (t ^ k / (1 + t)) - (15 * t ^ k - 11 * t ^ (k + 1) + 5 * t ^ (k + 2) - t ^ (k + 3))
        = t ^ k * (1 - t) ^ 4 / (1 + t) := by
      field_simp
      ring
    rw [e]
    positivity
  rw [integral_sub ((integ k).const_mul 16) hp, integral_const_mul] at h
  have hpoly : ∫ t in (0:ℝ)..1, (15 * t ^ k - 11 * t ^ (k + 1) + 5 * t ^ (k + 2) - t ^ (k + 3)) =
      15 / ((k : ℝ) + 1) - 11 / ((k : ℝ) + 2) + 5 / ((k : ℝ) + 3) - 1 / ((k : ℝ) + 4) := by
    rw [integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_pow, integral_pow, integral_pow, integral_pow]
    · push_cast; ring
    all_goals first
      | (apply Continuous.intervalIntegrable; fun_prop)
  rw [hpoly, ← I_succ] at h
  linarith

end ChemlaCutoffAux

open ChemlaCutoffAux in
theorem solution (η : ℝ) (hη : 0 < η) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) - 1) * η ≤ Chemla2026.cutoff η m ∧ Chemla2026.cutoff η m ≤ m * η ∧
      0 < Chemla2026.cutoff η (m + 1) - Chemla2026.cutoff η m ∧
      Chemla2026.cutoff η (m + 1) - Chemla2026.cutoff η m ≤ η := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hx := I_pos n
  have hy := I_pos (n + 1)
  have hrec := I_rec n
  have hdec := I_dec n
  have h4 := I_fourth (n + 1)
  set x := I (n + 1) with hxdef
  set y := I (n + 2) with hydef
  simp only [cutoff]
  rw [show n + 1 + 1 = n + 2 by ring]
  rw [← hydef]
  push_cast
  set M : ℝ := (n : ℝ) + 1 with hM
  have hM1 : 1 ≤ M := by simp [hM]
  have hxy : x + y = 1 / M := by rw [hrec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (m-1) η ≤ η / (2x)
    rw [le_div_iff₀ (by positivity)]
    rcases n with _ | p
    · norm_num [hM]; positivity
    · have hr := I_rec p
      have hd := I_dec p
      have hpx : I (p + 1 + 1) = x := rfl
      rw [show p + 2 = p + 1 + 1 by ring, hpx] at hr hd
      have hp0 : (0:ℝ) < (p : ℝ) + 1 := by positivity
      have : 2 * x * ((p : ℝ) + 1) < 1 := by
        rw [eq_div_iff hp0.ne'] at hr
        nlinarith
      have : ((p + 1 : ℕ) : ℝ) + 1 - 1 = (p : ℝ) + 1 := by push_cast; ring
      rw [hM, this]
      nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ 2 * x * M := by
      rw [eq_div_iff (by positivity)] at hxy
      nlinarith
    nlinarith
  · rw [sub_pos]
    apply div_lt_div_of_pos_left hη (by positivity)
    linarith
  · -- the main estimate
    have hU : 2 * M * y < 1 := by
      rw [eq_div_iff (by positivity)] at hxy
      nlinarith
    set L : ℝ := (15 / (M + 1) - 11 / (M + 2) + 5 / (M + 3) - 1 / (M + 4)) / 16 with hLdef
    have hLy : L ≤ y := by
      have e1 : ((n + 1 : ℕ) : ℝ) + 1 = M + 1 := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℝ) + 2 = M + 2 := by push_cast; ring
      have e3 : ((n + 1 : ℕ) : ℝ) + 3 = M + 3 := by push_cast; ring
      have e4 : ((n + 1 : ℕ) : ℝ) + 4 = M + 4 := by push_cast; ring
      rw [e1, e2, e3, e4] at h4
      rw [hLdef]
      linarith
    have hgL : 2 * M * L ^ 2 - 2 * L * (M + 1) + 1 ≤ 0 := by
      set D : ℝ := (M + 1) * (M + 2) * (M + 3) * (M + 4) with hD
      set N : ℝ := 8 * M ^ 3 + 76 * M ^ 2 + 240 * M + 262 with hN
      have hDpos : 0 < D := by positivity
      have hLN : L = N / (16 * D) := by
        rw [hLdef, hN, hD]
        field_simp
        ring
      have key : 256 * D ^ 2 * (2 * M * L ^ 2 - 2 * L * (M + 1) + 1) =
          2 * M * N ^ 2 - 32 * N * D * (M + 1) + 256 * D ^ 2 := by
        rw [hLN]
        field_simp
        ring
      have hP : 2 * M * N ^ 2 - 32 * N * D * (M + 1) + 256 * D ^ 2 ≤ 0 := by
        have hs : 0 ≤ M - 1 := by linarith
        rw [hN, hD]
        have : 2 * M * (8 * M ^ 3 + 76 * M ^ 2 + 240 * M + 262) ^ 2 -
            32 * (8 * M ^ 3 + 76 * M ^ 2 + 240 * M + 262) *
              ((M + 1) * (M + 2) * (M + 3) * (M + 4)) * (M + 1) +
            256 * ((M + 1) * (M + 2) * (M + 3) * (M + 4)) ^ 2 =
            -(127288 + 97080 * (M - 1) + 26976 * (M - 1) ^ 2 + 3808 * (M - 1) ^ 3 +
              416 * (M - 1) ^ 4 + 32 * (M - 1) ^ 5) := by
          ring
        rw [this]
        have : 0 ≤ 127288 + 97080 * (M - 1) + 26976 * (M - 1) ^ 2 + 3808 * (M - 1) ^ 3 +
            416 * (M - 1) ^ 4 + 32 * (M - 1) ^ 5 := by
          positivity
        linarith
      have hD2 : 0 < 256 * D ^ 2 := by positivity
      by_contra hc
      push Not at hc
      have := mul_pos hD2 hc
      linarith
    -- convexity: g(y) ≤ 0 on [L, U]
    set U : ℝ := 1 / (2 * M) with hUdef
    have hyU : y < U := by
      rw [hUdef, lt_div_iff₀ (by positivity)]
      linarith
    have hgU : 2 * M * U ^ 2 - 2 * U * (M + 1) + 1 ≤ 0 := by
      rw [hUdef]
      have hM0 : 0 < M := by linarith
      field_simp
      nlinarith
    have hgy : 2 * M * y ^ 2 - 2 * y * (M + 1) + 1 ≤ 0 := by
      have hUL : 0 < U - L := by linarith
      have iden : (U - L) * (2 * M * y ^ 2 - 2 * y * (M + 1) + 1) =
          (U - y) * (2 * M * L ^ 2 - 2 * L * (M + 1) + 1) +
          (y - L) * (2 * M * U ^ 2 - 2 * U * (M + 1) + 1) -
          2 * M * (y - L) * (U - y) * (U - L) := by ring
      have t1 : (U - y) * (2 * M * L ^ 2 - 2 * L * (M + 1) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hgL
      have t2 : (y - L) * (2 * M * U ^ 2 - 2 * U * (M + 1) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hgU
      have t3 : 0 ≤ 2 * M * (y - L) * (U - y) * (U - L) := by
        have : 0 ≤ y - L := by linarith
        have : 0 ≤ U - y := by linarith
        have : 0 ≤ M := by linarith
        positivity
      by_contra hc
      push Not at hc
      have := mul_pos hUL hc
      linarith
    have hxe : x = 1 / M - y := by linarith
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    have hM0 : 0 < M := by linarith
    have hxM : x * M = 1 - y * M := by
      rw [hxe]; field_simp
    rw [← hxdef]
    have k1 : M * (x - y) ≤ M * (2 * x * y) := by nlinarith
    have k2 : x - y ≤ 2 * x * y := le_of_mul_le_mul_left k1 hM0
    nlinarith
