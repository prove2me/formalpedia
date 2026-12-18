-- Prove2me | solution 1 for ChoresWMMS.dyadic_rounding_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:23:10.578797+00:00
-- url     : https://prove2.me/submissions/30db1e3b-5623-40e3-bbde-220361301e63

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.BitIndices

namespace ChoresWMMS
namespace DR

lemma round_bounds (w1 x : ℝ) (hw : 0 < w1) (hx : 0 < x) (hx1 : x ≤ w1) :
    0 ≤ ⌈Real.logb (1/2) (x / w1)⌉ ∧ x / 2 < w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (x / w1)⌉ ∧
      w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (x / w1)⌉ ≤ x := by
  have hy0 : 0 < x / w1 := div_pos hx hw
  have hy1 : x / w1 ≤ 1 := (div_le_one hw).mpr hx1
  have hyx : x = w1 * (x / w1) := by field_simp
  generalize x / w1 = y at hy0 hy1 hyx ⊢
  generalize hq : ⌈Real.logb (1/2) y⌉ = q
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.logb (1/2) y = -Real.log y / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv]; ring
  have hlogy : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1
  have h1 : Real.logb (1/2) y ≤ q := hq ▸ Int.le_ceil _
  have h2 : (q:ℝ) < Real.logb (1/2) y + 1 := hq ▸ Int.ceil_lt_add_one _
  rw [hL] at h1 h2
  have h1' : -Real.log y ≤ q * Real.log 2 := by rwa [div_le_iff₀ hl2] at h1
  have h2' : (q:ℝ) * Real.log 2 < -Real.log y + Real.log 2 := by
    rw [div_add_one hl2.ne', lt_div_iff₀ hl2] at h2; linarith
  have hP : 0 < (2:ℝ) ^ q := zpow_pos (by norm_num) q
  have hX : Real.log ((2:ℝ)^q * y) = q * Real.log 2 + Real.log y := by
    rw [Real.log_mul hP.ne' hy0.ne', Real.log_zpow]
  have hXpos : 0 < (2:ℝ)^q * y := mul_pos hP hy0
  have hX1 : 1 ≤ (2:ℝ)^q * y := by
    rw [← Real.log_nonneg_iff hXpos, hX]; linarith
  have hX2 : (2:ℝ)^q * y < 2 := by
    rw [← Real.log_lt_log_iff hXpos (by norm_num), hX]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (0:ℝ) ≤ -Real.log y / Real.log 2 := div_nonneg (by linarith) hl2.le
    have : (0:ℝ) ≤ q := le_trans h0 h1
    exact_mod_cast this
  · rw [lt_div_iff₀ hP, hyx]; nlinarith [mul_lt_mul_of_pos_left hX2 hw]
  · rw [div_le_iff₀ hP, hyx]; nlinarith [mul_le_mul_of_nonneg_left hX1 hw.le]

end DR
end ChoresWMMS

open ChoresWMMS ChoresWMMS.DR in
theorem solution {ι : Type} (B : Finset ι) (v : ι → ℝ) (w1 : ℝ) (p : ℕ)
    (hw : 0 < w1) (hv : ∀ e ∈ B, 0 < v e) (hB : ∑ e ∈ B, v e = w1 / 2 ^ p) :
    (∀ e ∈ B, 0 ≤ ⌈Real.logb (1/2) (v e / w1)⌉ ∧
        v e / 2 < w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ ∧
        w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ ≤ v e) ∧
    ∃ qs : List ℕ, (∀ t ∈ qs, 1 ≤ t) ∧
      ∑ e ∈ B, v e - ∑ e ∈ B, w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ =
        (qs.map fun t => w1 / (2:ℝ) ^ t).sum := by
  classical
  have hle : ∀ e ∈ B, v e ≤ w1 := by
    intro e he
    have h1 : v e ≤ ∑ e ∈ B, v e := Finset.single_le_sum (fun i hi => (hv i hi).le) he
    have h2 : w1 / 2^p ≤ w1 := div_le_self hw.le (one_le_pow₀ (by norm_num))
    linarith
  have hR := fun e he => round_bounds w1 (v e) hw (hv e he) (hle e he)
  refine ⟨hR, ?_⟩
  let qn : ι → ℕ := fun e => (⌈Real.logb (1/2) (v e / w1)⌉).toNat
  have hqn : ∀ e ∈ B, w1 / (2:ℝ) ^ ⌈Real.logb (1/2) (v e / w1)⌉ = w1 / (2:ℝ)^(qn e) := by
    intro e he
    show _ = w1 / (2:ℝ)^((⌈Real.logb (1/2) (v e / w1)⌉).toNat)
    rw [← zpow_natCast, Int.toNat_of_nonneg (hR e he).1]
  rw [Finset.sum_congr rfl hqn]
  have hBne : B.Nonempty := by
    apply Finset.nonempty_of_sum_ne_zero (f := v)
    rw [hB]; positivity
  have hsv' : 0 < ∑ e ∈ B, w1 / (2:ℝ)^(qn e) := Finset.sum_pos (fun e _ => by positivity) hBne
  have hdle : 0 ≤ ∑ e ∈ B, v e - ∑ e ∈ B, w1 / (2:ℝ)^(qn e) := by
    rw [sub_nonneg]; apply Finset.sum_le_sum; intro e he; rw [← hqn e he]; exact (hR e he).2.2
  have hdlt : ∑ e ∈ B, v e - ∑ e ∈ B, w1 / (2:ℝ)^(qn e) < w1 := by
    have h2 : w1 / 2^p ≤ w1 := div_le_self hw.le (one_le_pow₀ (by norm_num))
    linarith
  set Q := max p (B.sup qn) with hQ
  have hpQ : p ≤ Q := le_max_left _ _
  have hqQ : ∀ e ∈ B, qn e ≤ Q := fun e he => le_trans (Finset.le_sup (f := qn) he) (le_max_right _ _)
  have hpos : (0:ℝ) < 2^Q := by positivity
  have hsplit : ∀ a, a ≤ Q → (2:ℝ)^Q = 2^a * 2^(Q-a) := fun a ha => by
    rw [← pow_add, Nat.add_sub_cancel' ha]
  have k1 : w1 / (2:ℝ)^p = w1 * (2:ℝ)^(Q-p) / 2^Q := by
    rw [hsplit p hpQ]; field_simp
  have k2 : ∀ e ∈ B, w1 / (2:ℝ)^(qn e) = w1 * (2:ℝ)^(Q - qn e) / 2^Q := fun e he => by
    rw [hsplit (qn e) (hqQ e he)]; field_simp
  let M : ℤ := 2^(Q-p) - ∑ e ∈ B, (2:ℤ)^(Q - qn e)
  have hdiff : ∑ e ∈ B, v e - ∑ e ∈ B, w1 / (2:ℝ)^(qn e) = w1 * (M:ℝ) / 2^Q := by
    rw [hB, k1, Finset.sum_congr rfl k2]
    simp only [M]; push_cast
    rw [mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
  rw [hdiff] at hdle hdlt ⊢
  have hM0 : (0:ℝ) ≤ M := by
    have := hdle; rw [le_div_iff₀ hpos, zero_mul] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hw
  have hMQ : (M:ℝ) < 2^Q := by
    rw [div_lt_iff₀ hpos] at hdlt
    nlinarith
  have hM0' : 0 ≤ M := by exact_mod_cast hM0
  set N := M.toNat with hN
  have hNM : (N:ℝ) = M := by
    rw [hN]; exact_mod_cast Int.toNat_of_nonneg hM0'
  have hNQ : N < 2^Q := by
    have : (N:ℝ) < (2:ℝ)^Q := hNM ▸ hMQ
    exact_mod_cast this
  have hjQ : ∀ j ∈ N.bitIndices, j < Q := fun j hj =>
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices hj) hNQ)
  refine ⟨N.bitIndices.map (fun j => Q - j), ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have := hjQ j hj; omega
  · rw [List.map_map]
    have hpt : ∀ j ∈ N.bitIndices, ((fun t => w1 / (2:ℝ)^t) ∘ (fun j => Q - j)) j
        = w1 / 2^Q * (2:ℝ)^j := fun j hj => by
      simp only [Function.comp]
      rw [hsplit (Q - j) (Nat.sub_le _ _), Nat.sub_sub_self (hjQ j hj).le]; field_simp
    rw [List.map_congr_left hpt, List.sum_map_mul_left]
    have hsumN : (N.bitIndices.map fun j => (2:ℝ)^j).sum = (N:ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) (Nat.sum_map_two_pow_bitIndices N)
      rw [Nat.cast_list_sum, List.map_map] at this
      simpa [Function.comp_def] using this
    rw [hsumN, hNM]; ring
