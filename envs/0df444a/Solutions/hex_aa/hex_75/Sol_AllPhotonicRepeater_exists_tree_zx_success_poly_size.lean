-- Prove2me | solution 1 for AllPhotonicRepeater.exists_tree_zx_success_poly_size
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:43:47.564381+00:00
-- url     : https://prove2.me/submissions/c484929d-af27-434b-a218-b5f17eccd6e9

import Mathlib
import Definitions.hex_40.hex_78.Def_AllPhotonicRepeater_treeSize
import Definitions.hex_9b.hex_68.Def_AllPhotonicRepeater_zSuccess
import Definitions.hex_9e.hex_4e.Def_AllPhotonicRepeater_xSuccess


namespace AllPhotonicRepeaterSol
open AllPhotonicRepeater

lemma closed_forms (ε0 : ℝ) (b : ℕ → ℕ) :
    xSuccess ε0 1 b = 1 - (1 - (1 - ε0) ^ (b 1 + 1)) ^ b 0 ∧
    zSuccess ε0 1 b = (1 - ε0 ^ (b 1 + 1)) ^ b 0 ∧
    treeSize 1 b = b 0 + b 0 * b 1 := by
  have h2 : indirectZSuccess ε0 1 b 2 = 0 := by
    rw [indirectZSuccess]; simp
  have h1 : indirectZSuccess ε0 1 b 1 = 1 - ε0 ^ b 1 := by
    rw [indirectZSuccess]; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold xSuccess
    rw [indirectZSuccess]
    simp [h2, pow_succ]
    ring_nf
  · unfold zSuccess
    rw [h1]; ring_nf
  · simp [treeSize, Finset.sum_range_succ, Finset.prod_range_succ]


lemma one_sub_pow_le (a : ℝ) (ha1 : a ≤ 1) (n : ℕ) :
    1 - (1 - a) ^ n ≤ n * a := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) n
  rw [← sub_eq_add_neg] at this
  linarith

lemma pow_mul_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (1 - q) ^ n * (1 + n * q) ≤ 1 := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ q by linarith) n
  calc (1 - q) ^ n * (1 + n * q) ≤ (1 - q) ^ n * (1 + q) ^ n :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
    _ = (1 - q ^ 2) ^ n := by rw [← mul_pow]; ring_nf
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

end AllPhotonicRepeaterSol

open AllPhotonicRepeater AllPhotonicRepeaterSol in
theorem solution (ε0 : ℝ) (h0 : 0 ≤ ε0) (h1 : ε0 < 1 / 2) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ l : ℕ, ∃ b : ℕ → ℕ, 1 ≤ l ∧ (∀ i ≤ l, 1 ≤ b i) ∧
        1 - AllPhotonicRepeater.zSuccess ε0 l b ≤ δ ∧
        1 - AllPhotonicRepeater.xSuccess ε0 l b ≤ δ ∧
        (AllPhotonicRepeater.treeSize l b : ℝ) ≤ C * (1 / δ) ^ k := by
  set p := 1 - ε0 with hp
  set r := ε0 / p with hr
  have hp0 : 1 / 2 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg h0 (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hεr : ε0 = r * p := by rw [hr]; field_simp
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hr1
  have hj0 : j ≠ 0 := by rintro rfl; norm_num at hj
  set J := j + 1 with hJdef
  have hJ2 : 2 ≤ J := by omega
  have hJ : r ^ J ≤ 1 / 2 := le_trans (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ j)) hj.le
  refine ⟨8 * J * 4 ^ J, 2 * J + 3, ?_⟩
  intro δ hδ0 hδ1
  set x := 1 / δ with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hδ0]; linarith
  have hδx : δ = 1 / x := by rw [hx]; field_simp
  have hex : ∃ t : ℕ, 2 * x ^ 2 ≤ (2 : ℝ) ^ t :=
    (pow_unbounded_of_one_lt _ (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  classical
  set t := Nat.find hex with htdef
  have ht : 2 * x ^ 2 ≤ (2 : ℝ) ^ t := Nat.find_spec hex
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at ht; simp at ht; nlinarith
  have ht' : (2 : ℝ) ^ t ≤ 4 * x ^ 2 := by
    have := Nat.find_min hex (Nat.pred_lt ht0)
    push Not at this
    rw [← htdef, Nat.pred_eq_sub_one] at this
    have e : (2 : ℝ) ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e]; linarith
  set m := J * t with hmdef
  have hm2 : 2 ≤ m := by
    have : 1 ≤ t := Nat.one_le_iff_ne_zero.2 ht0
    nlinarith
  set q := p ^ m with hq
  have hq0 : 0 < q := pow_pos (by linarith) _
  have hq1 : q ≤ 1 := pow_le_one₀ (by linarith) hp1
  set b0 := ⌈x / q⌉₊ with hb0
  have hxq : 1 ≤ x / q := by rw [le_div_iff₀ hq0]; linarith
  have hb0ge : x / q ≤ b0 := Nat.le_ceil _
  have hb0le : (b0 : ℝ) ≤ 2 * x / q := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x / q by linarith)
    rw [mul_div_assoc]; linarith
  have hb0pos : 1 ≤ b0 := by exact_mod_cast hxq.trans hb0ge
  let b : ℕ → ℕ := fun i => if i = 0 then b0 else m - 1
  have hb1 : b 1 + 1 = m := by simp [b]; omega
  have hbb0 : b 0 = b0 := by simp [b]
  obtain ⟨hX, hZ, hT⟩ := closed_forms ε0 b
  rw [hb1, hbb0] at hX hZ
  refine ⟨1, b, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · simpa [b] using hb0pos
    · simp [b]; omega
  · -- Z
    rw [hZ]
    have ha : ε0 ^ m = r ^ m * q := by rw [hεr, mul_pow]
    have hrm : r ^ m ≤ 1 / (2 * x ^ 2) := by
      calc r ^ m = (r ^ J) ^ t := by rw [hmdef, pow_mul]
        _ ≤ (1 / 2) ^ t := pow_le_pow_left₀ (pow_nonneg hr0 _) hJ t
        _ = 1 / 2 ^ t := by rw [one_div_pow]
        _ ≤ 1 / (2 * x ^ 2) := one_div_le_one_div_of_le (by positivity) ht
    have hεm1 : ε0 ^ m ≤ 1 := pow_le_one₀ h0 (by linarith)
    calc 1 - (1 - ε0 ^ m) ^ b0 ≤ b0 * ε0 ^ m := one_sub_pow_le _ hεm1 _
      _ ≤ (2 * x / q) * (r ^ m * q) := by
          rw [ha]; exact mul_le_mul_of_nonneg_right hb0le (by positivity)
      _ = 2 * x * r ^ m := by field_simp
      _ ≤ 2 * x * (1 / (2 * x ^ 2)) := by gcongr
      _ = δ := by rw [hδx]; field_simp
  · -- X
    rw [hX]
    have key := pow_mul_le q hq0.le hq1 b0
    have hbq : x ≤ b0 * q := by rwa [div_le_iff₀ hq0] at hb0ge
    have hpow0 : 0 ≤ (1 - q) ^ b0 := pow_nonneg (by linarith) _
    have : (1 - q) ^ b0 * x ≤ 1 := by nlinarith
    rw [hδx, le_div_iff₀ (by linarith)]
    linarith
  · -- size
    rw [hT]
    have hcast : ((b 0 + b 0 * b 1 : ℕ) : ℝ) = (b0 : ℝ) * m := by
      have : b 0 + b 0 * b 1 = b0 * m := by rw [hbb0, ← hb1]; ring
      rw [this]; push_cast; ring
    rw [hcast]
    have hinvq : 1 / q ≤ 4 ^ J * x ^ (2 * J) := by
      calc 1 / q = (1 / p) ^ m := by rw [hq, one_div_pow]
        _ ≤ 2 ^ m := pow_le_pow_left₀ (by positivity)
            (by rw [div_le_iff₀ (by linarith)]; linarith) m
        _ = ((2 : ℝ) ^ t) ^ J := by rw [hmdef, ← pow_mul, mul_comm]
        _ ≤ (4 * x ^ 2) ^ J := pow_le_pow_left₀ (by positivity) ht' J
        _ = 4 ^ J * x ^ (2 * J) := by rw [mul_pow, ← pow_mul]
    have hmle : (m : ℝ) ≤ J * (4 * x ^ 2) := by
      have : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
      rw [hmdef]; push_cast
      exact mul_le_mul_of_nonneg_left (this.trans ht') (by positivity)
    calc (b0 : ℝ) * m ≤ (2 * x / q) * (J * (4 * x ^ 2)) :=
          mul_le_mul hb0le hmle (by positivity) (by positivity)
      _ = 2 * x * (1 / q) * (J * (4 * x ^ 2)) := by ring
      _ ≤ 2 * x * (4 ^ J * x ^ (2 * J)) * (J * (4 * x ^ 2)) := by gcongr
      _ = 8 * J * 4 ^ J * x ^ (2 * J + 3) := by ring
