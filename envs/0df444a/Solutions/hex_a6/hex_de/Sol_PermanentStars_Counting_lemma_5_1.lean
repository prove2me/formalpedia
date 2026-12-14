-- Prove2me | solution 1 for PermanentStars.Counting.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:50:43.110097+00:00
-- url     : https://prove2.me/submissions/d580a774-59d6-4618-b801-3602698b579a

import Definitions.hex_d7.hex_30.Def_PermanentStars_Counting_Partitions

open PermanentStars.Counting

namespace P2M_a6dee364

def k0 : ℕ := 32
def KK : ℕ := 2 ^ 20

def PP : Cutoffs where
  R := (Finset.Icc k0 KK).image (fun k => 2 ^ k)
  alpha := fun r => 1 / (4 * (Nat.log 2 r : ℚ) * r)

def cc : ℕ → ℚ := fun r => 2 - 1 / (2 * r)

def w (k : ℕ) : ℕ := if k = k0 then 2 ^ k0 + 1 else 2 ^ (k - 1)

lemma mem_R {r : ℕ} : r ∈ PP.R ↔ ∃ k ∈ Finset.Icc k0 KK, 2 ^ k = r := by
  simp [PP]

lemma alpha_pow (k : ℕ) : PP.alpha (2 ^ k) = 1 / (4 * (k : ℚ) * (2 : ℚ) ^ k) := by
  simp only [PP]
  rw [Nat.log_pow (by norm_num : 1 < 2)]
  push_cast
  ring

lemma block_bound (m : ℕ) : ∀ J, k0 ≤ J →
    (∑ k ∈ Finset.Icc k0 J, (if 2 ^ k < m then w k else 0)) ≤ 2 ^ J + 1 ∧
    (∑ k ∈ Finset.Icc k0 J, (if 2 ^ k < m then w k else 0)) ≤ m := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hw : w k0 = 2 ^ k0 + 1 := by simp [w]
    rw [hw]
    split_ifs with h
    · omega
    · omega
  | succ J hJ ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hw : w (J + 1) = 2 ^ J := by
      simp only [w, show J + 1 ≠ k0 by omega, if_false]
      congr 1
    rw [hw]
    have hp : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
    split_ifs with h
    · omega
    · omega

lemma harm_lower (a : ℕ) : ∀ b, a ≤ b →
    Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) ≤ ∑ k ∈ Finset.Ioc a b, (1 / (k : ℝ)) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb]
    have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have h1 : Real.log ((((b + 1 : ℕ) : ℝ) + 1) / ((a : ℝ) + 1)) =
        Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) + Real.log (((b : ℝ) + 2) / ((b : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have h2 : Real.log (((b : ℝ) + 2) / ((b : ℝ) + 1)) ≤ 1 / (((b + 1 : ℕ) : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((b : ℝ) + 2) / ((b : ℝ) + 1) by positivity)
      calc _ ≤ ((b : ℝ) + 2) / ((b : ℝ) + 1) - 1 := this
        _ = 1 / (((b + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
    rw [h1]
    linarith

lemma S_ge_one :
    (1 : ℚ) ≤ ∑ k ∈ Finset.Icc k0 KK, (w k : ℚ) * PP.alpha (2 ^ k) := by
  rw [Finset.Icc_eq_cons_Ioc (by simp [k0, KK]), Finset.sum_cons]
  have hk0 : (1 : ℚ) / 128 ≤ (w k0 : ℚ) * PP.alpha (2 ^ k0) := by
    rw [alpha_pow]
    simp only [w, if_true, k0]
    norm_num
  have hIoc : ∀ k ∈ Finset.Ioc k0 KK, (w k : ℚ) * PP.alpha (2 ^ k) = 1 / (8 * (k : ℚ)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [alpha_pow]
    have hw : w k = 2 ^ (k - 1) := by simp [w, show k ≠ k0 by omega]
    rw [hw]
    have hk1 : k = (k - 1) + 1 := by omega
    have hkpos : (0 : ℚ) < k := by
      have : 0 < k := by simp [k0] at hk; omega
      exact_mod_cast this
    push_cast
    conv_rhs => rw [hk1]
    conv_lhs => rw [hk1]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [Finset.sum_congr rfl hIoc]
  -- real bound
  have hreal : (1 : ℝ) ≤ 1 / 128 + ∑ k ∈ Finset.Ioc k0 KK, (1 / (8 * (k : ℝ))) := by
    have hh := harm_lower k0 KK (by simp [k0, KK])
    have hsum : ∑ k ∈ Finset.Ioc k0 KK, (1 / (8 * (k : ℝ))) =
        (1 / 8) * ∑ k ∈ Finset.Ioc k0 KK, (1 / (k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum]
    have hlog : 14 * Real.log 2 ≤ Real.log (((KK : ℝ) + 1) / ((k0 : ℝ) + 1)) := by
      have h14 : (14 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 14) := by
        rw [Real.log_pow]; norm_num
      rw [h14]
      apply Real.log_le_log (by positivity)
      simp only [KK, k0]
      push_cast
      rw [le_div_iff₀ (by norm_num)]
      norm_num
    have hl2 := Real.log_two_gt_d9
    nlinarith
  have hcast : ((1 / 128 + ∑ k ∈ Finset.Ioc k0 KK, (1 / (8 * (k : ℚ))) : ℚ) : ℝ) =
      1 / 128 + ∑ k ∈ Finset.Ioc k0 KK, (1 / (8 * (k : ℝ))) := by
    push_cast
    rfl
  have h2 : (1 : ℚ) ≤ 1 / 128 + ∑ k ∈ Finset.Ioc k0 KK, (1 / (8 * (k : ℚ))) := by
    have : ((1 : ℚ) : ℝ) ≤ ((1 / 128 + ∑ k ∈ Finset.Ioc k0 KK, (1 / (8 * (k : ℚ))) : ℚ) : ℝ) := by
      rw [hcast]; simpa using hreal
    exact_mod_cast this
  linarith

lemma covers (n : ℕ) : Covers PP n := by
  classical
  intro pi
  by_contra hcon
  push_neg at hcon
  have hL : ∀ k ∈ Finset.Icc k0 KK,
      PP.alpha (2 ^ k) * n < (largeCount pi.parts (2 ^ k) : ℚ) := by
    intro k hk
    have := hcon (2 ^ k)
    simp only [admissible, not_and, not_le] at this
    exact this (mem_R.mpr ⟨k, hk, rfl⟩)
  have hsum : ∑ B ∈ pi.parts, B.card = n := by
    rw [pi.sum_card_parts]; simp
  have h1 : (∑ k ∈ Finset.Icc k0 KK, w k * largeCount pi.parts (2 ^ k)) ≤ n := by
    calc ∑ k ∈ Finset.Icc k0 KK, w k * largeCount pi.parts (2 ^ k)
        = ∑ B ∈ pi.parts, ∑ k ∈ Finset.Icc k0 KK, (if 2 ^ k < B.card then w k else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [largeCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ pi.parts, B.card :=
          Finset.sum_le_sum (fun B _ => (block_bound B.card KK (by simp [k0, KK])).2)
      _ = n := hsum
  have hS := S_ge_one
  have h2 : (∑ k ∈ Finset.Icc k0 KK, (w k : ℚ) * PP.alpha (2 ^ k)) * n <
      ∑ k ∈ Finset.Icc k0 KK, (w k : ℚ) * (largeCount pi.parts (2 ^ k) : ℚ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_lt_sum_of_nonempty ⟨k0, by simp [k0, KK]⟩
    intro k hk
    have hwpos : (0 : ℚ) < w k := by
      have : 0 < w k := by simp only [w]; split_ifs <;> positivity
      exact_mod_cast this
    calc (w k : ℚ) * PP.alpha (2 ^ k) * n = w k * (PP.alpha (2 ^ k) * n) := by ring
      _ < w k * largeCount pi.parts (2 ^ k) := mul_lt_mul_of_pos_left (hL k hk) hwpos
  have h3 : (∑ k ∈ Finset.Icc k0 KK, (w k : ℚ) * (largeCount pi.parts (2 ^ k) : ℚ)) ≤ n := by
    exact_mod_cast h1
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  set S := ∑ k ∈ Finset.Icc k0 KK, (w k : ℚ) * PP.alpha (2 ^ k) with hSdef
  set L := ∑ k ∈ Finset.Icc k0 KK, (w k : ℚ) * (largeCount pi.parts (2 ^ k) : ℚ) with hLdef
  have h4 : (n : ℚ) ≤ S * n := by
    calc (n : ℚ) = 1 * n := by ring
      _ ≤ S * n := mul_le_mul_of_nonneg_right hS hn0
  linarith

lemma exponent_lt (k : ℕ) (hk : 25 ≤ k) :
    exponent ((1 / (4 * (k : ℝ) * (2 : ℝ) ^ k))) (2 - 1 / (2 * (2 : ℝ) ^ k)) < 1 := by
  set r : ℝ := (2 : ℝ) ^ k with hr
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hrpos : 0 < r := by linarith
  have hk25 : (25 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set α : ℝ := 1 / (4 * k * r) with hα
  have hαpos : 0 < α := by positivity
  have hα1 : α < 1 := by
    rw [hα, div_lt_one (by positivity)]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold exponent entropy
  have hre : Real.log (2 - 1 / (2 * r)) / Real.log 2 + Real.binEntropy α / Real.log 2 -
      α * (Real.log (2 - 1 / (2 * r) - 1) / Real.log 2) =
      (Real.log (2 - 1 / (2 * r)) + Real.binEntropy α - α * Real.log (2 - 1 / (2 * r) - 1)) /
        Real.log 2 := by
    field_simp
  rw [hre, div_lt_one hlog2]
  have ha : Real.log (2 - 1 / (2 * r)) ≤ Real.log 2 - 1 / (4 * r) := by
    have h1 : (2 : ℝ) - 1 / (2 * r) = 2 * (1 - 1 / (4 * r)) := by field_simp; ring
    have h2 : (0 : ℝ) < 1 - 1 / (4 * r) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [h1, Real.log_mul (by norm_num) h2.ne']
    have := Real.log_le_sub_one_of_pos h2
    linarith
  have hb : -(α * Real.log (2 - 1 / (2 * r) - 1)) ≤ α := by
    have h1 : (2 : ℝ) - 1 / (2 * r) - 1 = 1 - 1 / (2 * r) := by ring
    rw [h1]
    have hpos : (0 : ℝ) < 1 - 1 / (2 * r) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have h3 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 - 1 / (2 * r))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      have : 1 / (2 * r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    nlinarith
  have hc : Real.binEntropy α ≤ α * Real.log (4 * k * r) + α := by
    unfold Real.binEntropy
    have h1 : Real.log α⁻¹ = Real.log (4 * k * r) := by
      rw [hα, one_div, inv_inv]
    have h2 : (1 - α) * Real.log (1 - α)⁻¹ ≤ α := by
      rw [Real.log_inv]
      have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - α by linarith)
      have hne : 1 - α ≠ 0 := by linarith
      have h3 : (1 - α) * ((1 - α)⁻¹ - 1) = α := by
        rw [mul_sub, mul_inv_cancel₀ hne]
        ring
      nlinarith
    rw [h1]
    linarith
  have hd : Real.log (4 * k * r) = 2 * Real.log 2 + Real.log k + k * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      hr, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlogk : Real.log k ≤ 3 * Real.log 2 + k / 8 - 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k / 8 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at this
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hl2 := Real.log_two_lt_d9
  have hX : 2 * Real.log 2 + Real.log k + k * Real.log 2 + 2 < k := by nlinarith
  have hmain : α * Real.log (4 * k * r) + 2 * α < 1 / (4 * r) := by
    rw [hd]
    have : α * (2 * Real.log 2 + Real.log k + k * Real.log 2) + 2 * α =
        (2 * Real.log 2 + Real.log k + k * Real.log 2 + 2) / (4 * k * r) := by
      rw [hα]; ring
    rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma params (r : ℕ) (hr : r ∈ PP.R) :
    0 < PP.alpha r ∧ PP.alpha r < 1 / 2 ∧
        1 < cc r ∧ cc r < 2 ∧ 1 ≤ cc r * (cc r - 1) ^ (r - 1) ∧
        exponent (PP.alpha r : ℝ) (cc r : ℝ) < 1 := by
  obtain ⟨k, hk, rfl⟩ := mem_R.mp hr
  rw [Finset.mem_Icc] at hk
  have hk' : 25 ≤ k := by simp [k0] at hk; omega
  have hkpos : (0 : ℚ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hr1 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
  rw [alpha_pow]
  have hcc : cc (2 ^ k) = 2 - 1 / (2 * (2 : ℚ) ^ k) := by simp [cc]
  rw [hcc]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : (1 : ℚ) ≤ k * 2 ^ k := one_le_mul_of_one_le_of_one_le hk1 hr1
    linarith
  · have : 1 / (2 * (2 : ℚ) ^ k) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  · have : 0 < 1 / (2 * (2 : ℚ) ^ k) := by positivity
    linarith
  · -- Bernoulli
    set R : ℚ := (2 : ℚ) ^ k with hR
    have hcast : (((2 ^ k - 1 : ℕ)) : ℚ) = R - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), hR]
      push_cast
      ring
    have hbern := one_add_mul_le_pow (show (-2 : ℚ) ≤ -(1 / (2 * R)) by
      have : 1 / (2 * R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith) (2 ^ k - 1)
    rw [hcast] at hbern
    have h1 : (2 - 1 / (2 * R) - 1) = 1 + -(1 / (2 * R)) := by ring
    rw [h1]
    have hcpos : (0 : ℚ) ≤ 2 - 1 / (2 * R) := by
      have : 1 / (2 * R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h2 : (2 - 1 / (2 * R)) * (1 + (R - 1) * -(1 / (2 * R))) = 1 + (3 * R - 1) / (4 * R ^ 2) := by
      field_simp
      ring
    have h3 : 0 ≤ (3 * R - 1) / (4 * R ^ 2) := by
      apply div_nonneg _ (by positivity); linarith
    calc (1 : ℚ) ≤ (2 - 1 / (2 * R)) * (1 + (R - 1) * -(1 / (2 * R))) := by rw [h2]; linarith
      _ ≤ (2 - 1 / (2 * R)) * (1 + -(1 / (2 * R))) ^ (2 ^ k - 1) :=
          mul_le_mul_of_nonneg_left hbern hcpos
  · have := exponent_lt k hk'
    push_cast
    exact this

theorem main :
    ∃ (P : Cutoffs) (c : ℕ → ℚ), P.Valid ∧
      (∀ r ∈ P.R, 0 < P.alpha r ∧ P.alpha r < 1 / 2 ∧
        1 < c r ∧ c r < 2 ∧ 1 ≤ c r * (c r - 1) ^ (r - 1) ∧
        exponent (P.alpha r : ℝ) (c r : ℝ) < 1) ∧
      ∀ n : ℕ, Covers P n := by
  refine ⟨PP, cc, ⟨?_, ?_, ?_⟩, params, covers⟩
  · exact ⟨2 ^ k0, mem_R.mpr ⟨k0, by simp [k0, KK], rfl⟩⟩
  · intro r hr
    obtain ⟨k, -, rfl⟩ := mem_R.mp hr
    exact Nat.one_le_two_pow
  · intro r hr
    obtain ⟨h1, h2, -⟩ := params r hr
    exact ⟨h1.le, by linarith⟩

end P2M_a6dee364

theorem solution :
    ∃ (P : Cutoffs) (c : ℕ → ℚ), P.Valid ∧
      (∀ r ∈ P.R, 0 < P.alpha r ∧ P.alpha r < 1 / 2 ∧
        1 < c r ∧ c r < 2 ∧ 1 ≤ c r * (c r - 1) ^ (r - 1) ∧
        exponent (P.alpha r : ℝ) (c r : ℝ) < 1) ∧
      ∀ n : ℕ, Covers P n :=
  P2M_a6dee364.main
