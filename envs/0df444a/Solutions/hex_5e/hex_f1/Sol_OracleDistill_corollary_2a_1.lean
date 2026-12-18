-- Prove2me | solution 1 for OracleDistill.corollary_2a_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:02:24.349749+00:00
-- url     : https://prove2.me/submissions/4670c416-0ccc-414b-868c-5cb7fd6a6c8f

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_bd.hex_f8.Thm_OracleDistill_theorem_2a
import Theorems.hex_7e.hex_0d.Thm_OracleDistill_lemma_4

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable


namespace C2A

lemma neglog_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    -Real.log (1 - x) ≤ (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) n
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.mp h).1
  linarith

lemma ent_numeric : Real.binEntropy (61 / 1000) ≤ Real.log 2 / 3 := by
  unfold Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  have h2 := Real.log_two_gt_d9
  have hA := neglog_le (1 / 5) (by norm_num) (by norm_num) 4
  have hB := neglog_le (3 / 64) (by norm_num) (by norm_num) 3
  have hC := neglog_le (61 / 1000) (by norm_num) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hA hB hC
  norm_num at hA hB hC
  have e1 : Real.log (61 / 1000) = -(3 * Real.log 2) - 3 * (-Real.log (4 / 5)) - (-Real.log (61 / 64)) := by
    have : (61 / 1000 : ℝ) = (61 / 64) * (4 / 5) ^ 3 / 2 ^ 3 := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have e2 : (1 : ℝ) - 61 / 1000 = 939 / 1000 := by norm_num
  have e3 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
  have e4 : (1 : ℝ) - 3 / 64 = 61 / 64 := by norm_num
  try rw [e3] at hA
  try rw [e4] at hB
  try rw [e2] at hC
  rw [e1, e2]
  nlinarith

lemma ent_le_third (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 61 / 1000) : H2 α ≤ 1 / 3 := by
  unfold H2
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
    (show α ∈ Set.Icc (0 : ℝ) 2⁻¹ from ⟨hα0.le, by norm_num; linarith⟩)
    (show (61 / 1000 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ from ⟨by norm_num, by norm_num⟩) hα1
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [div_le_iff₀ hl]
  have := ent_numeric
  linarith

lemma ent_lip (β α : ℝ) (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α < 1) :
    Real.binEntropy α - Real.binEntropy β ≤ (α - β) * (Real.log (1 - β) - Real.log β) := by
  unfold Real.binEntropy
  rw [Real.log_inv, Real.log_inv, Real.log_inv, Real.log_inv]
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  have h1 := Real.log_le_sub_one_of_pos (show 0 < β / α by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 - β) / (1 - α) by
    apply div_pos <;> linarith)
  rw [Real.log_div hβ0.ne' hα0.ne'] at h1
  rw [Real.log_div (by linarith) (by linarith)] at h2
  have h1' : α * (Real.log β - Real.log α) ≤ α * (β / α - 1) := mul_le_mul_of_nonneg_left h1 hα0.le
  have h2' : (1 - α) * (Real.log (1 - β) - Real.log (1 - α)) ≤ (1 - α) * ((1 - β) / (1 - α) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have e1 : α * (β / α - 1) = β - α := by field_simp
  have hne : (1 - α) ≠ 0 := by linarith
  have e2 : (1 - α) * ((1 - β) / (1 - α) - 1) = α - β := by field_simp; ring
  rw [e1] at h1'
  rw [e2] at h2'
  nlinarith [h1', h2']

end C2A

/-- **Corollary 2a.1** (Query complexity lower bound for distilling Grover oracles while correcting
`r = ⌊αn⌋` errors; arXiv:2609.31596v1, Corollary 2a.1, p. 87). Any OD protocol as in Theorem 2a, with
error weight `r = ⌊αn⌋` for a constant `α ∈ (0, 0.061]`, must satisfy `T_OD = Ω̃(N^{H(α)})` (F49).
Encoding of `Ω̃`: there are `c > 0`, `k ≥ 0` and `n₀` (depending on `α`) with
`T_OD ≥ c N^{H(α)}/n^k` for all `n ≥ n₀` and every such protocol. -/
theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 61 / 1000) :
    ∃ c k : ℝ, 0 < c ∧ 0 ≤ k ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (groverSet n) ϵ →
        (∃ C : ℕ → (Bits n → Bits 1) →
            Matrix (Kr n (Nat.floor (α * n))) (Kr n (Nat.floor (α * n))) ℂ,
          ∀ t < T, ∀ f ∈ groverSet n, KLC (Nat.floor (α * n)) (Q.preProj f t) (C t f)) →
        c * (2 : ℝ) ^ ((n : ℝ) * H2 α) / (n : ℝ) ^ k ≤ T := by
  obtain ⟨c₀, hc₀, h2a⟩ := theorem_2a
  refine ⟨c₀ / 2, 2, by positivity, by norm_num, Nat.ceil (1 / α) + 1, ?_⟩
  intro n hn ϵ hϵ A _ _ T Q hD hC
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hαn : 1 ≤ α * n := by
    have h1 : (1 / α : ℝ) ≤ Nat.ceil (1 / α) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / α) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h3 : 1 / α ≤ n := by linarith
    rw [div_le_iff₀ hα0] at h3
    linarith
  set r := Nat.floor (α * n) with hrdef
  have hr1 : 1 ≤ r := Nat.le_floor (by simpa using hαn)
  have hrle : (r : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hrge : α * n - 1 < r := Nat.sub_one_lt_floor _
  have hT := h2a n r hn1 ϵ hϵ T Q hD hC
  obtain ⟨hL4a, hL4b, hL4c, -⟩ := lemma_4 n hn1
  have hα12 : α ≤ 1 / 2 := by linarith
  have hMup : (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 α) := hL4b α hα0 hα12 r hrle
  have hrn2 : (r : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
  have hMlow : (2 : ℝ) ^ ((n : ℝ) * H2 ((r : ℝ) / n)) / (n + 1) ≤ (Mr n r : ℝ) :=
    le_trans (hL4c r hr1 hrn2).1 (hL4c r hr1 hrn2).2.1
  -- entropy comparison
  set β := (r : ℝ) / n with hβdef
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hβ0 : 0 < β := by positivity
  have hβα : β ≤ α := by rw [hβdef, div_le_iff₀ hnpos]; linarith
  have hαβ : α - β ≤ 1 / n := by
    rw [hβdef]
    have : α - (r : ℝ) / n = (α * n - r) / n := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hnpos.le
    linarith
  have hβn : 1 / (n : ℝ) ≤ β := by
    rw [hβdef]; exact div_le_div_of_nonneg_right hr1' hnpos.le
  have hlip := C2A.ent_lip β α hβ0 hβα (by linarith)
  have hβ1 : β ≤ 1 := by linarith
  have hlog1 : Real.log (1 - β) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlogβ0 : Real.log β ≤ 0 := Real.log_nonpos hβ0.le hβ1
  have hlogβ : -Real.log β ≤ Real.log n := by
    have : Real.log (1 / n) ≤ Real.log β := Real.log_le_log (by positivity) hβn
    rw [one_div, Real.log_inv] at this; linarith
  have h3 : (α - β) * (Real.log (1 - β) - Real.log β) ≤ (1 / n) * Real.log n := by
    have hab0 : 0 ≤ α - β := by linarith
    calc (α - β) * (Real.log (1 - β) - Real.log β) ≤ (α - β) * (-Real.log β) :=
          mul_le_mul_of_nonneg_left (by linarith) hab0
      _ ≤ (1 / n) * (-Real.log β) := mul_le_mul_of_nonneg_right hαβ (by linarith)
      _ ≤ (1 / n) * Real.log n := mul_le_mul_of_nonneg_left hlogβ (by positivity)
  have hent : (n : ℝ) * H2 α - n * H2 β ≤ Real.logb 2 n := by
    unfold H2
    have hl2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
    rw [Real.logb]
    have e : (n : ℝ) * (Real.binEntropy α / Real.log 2) - n * (Real.binEntropy β / Real.log 2) =
        n * (Real.binEntropy α - Real.binEntropy β) / Real.log 2 := by ring
    rw [e, div_le_div_iff_of_pos_right hl2]
    calc (n : ℝ) * (Real.binEntropy α - Real.binEntropy β) ≤ n * ((1 / n) * Real.log n) :=
          mul_le_mul_of_nonneg_left (le_trans hlip h3) hnpos.le
      _ = Real.log n := by field_simp
  have hpow : (2 : ℝ) ^ ((n : ℝ) * H2 α) / n ≤ (2 : ℝ) ^ ((n : ℝ) * H2 β) := by
    have e : (2 : ℝ) ^ ((n : ℝ) * H2 α) / n = (2 : ℝ) ^ ((n : ℝ) * H2 α - Real.logb 2 n) := by
      rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hnpos]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  -- the minimum is attained by `M_r`
  have hM1 : (1 : ℝ) ≤ Mr n r := by
    have : 1 ≤ Mr n r := by
      unfold Mr
      calc 1 = n.choose 0 := by simp
        _ ≤ ∑ j ∈ Finset.range (r + 1), n.choose j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (by simp)
    exact_mod_cast this
  have hH3 := C2A.ent_le_third α hα0 hα1
  have hmin : min (Mr n r : ℝ) (((Mr n r : ℝ) * 2 ^ n) ^ ((1 : ℝ) / 4)) = Mr n r := by
    apply min_eq_left
    have hM3 : (Mr n r : ℝ) ^ 3 ≤ 2 ^ n := by
      have h1 : (Mr n r : ℝ) ^ 3 ≤ ((2 : ℝ) ^ ((n : ℝ) * H2 α)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hMup 3
      have h2 : ((2 : ℝ) ^ ((n : ℝ) * H2 α)) ^ 3 = (2 : ℝ) ^ ((n : ℝ) * H2 α * 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have h3' : (2 : ℝ) ^ ((n : ℝ) * H2 α * 3) ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      rw [Real.rpow_natCast] at h3'
      linarith
    have hM4 : (Mr n r : ℝ) ^ 4 ≤ (Mr n r : ℝ) * 2 ^ n := by
      have : (Mr n r : ℝ) ^ 4 = (Mr n r : ℝ) * (Mr n r : ℝ) ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hM3 (by linarith)
    have h := Real.rpow_le_rpow (by positivity) hM4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : ((Mr n r : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = Mr n r := by
      rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
    rw [e] at h
    exact h
  rw [hmin] at hT
  -- assemble
  have hk : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hk]
  have hP : 0 < (2 : ℝ) ^ ((n : ℝ) * H2 α) := by positivity
  have hstep1 : c₀ / 2 * (2 : ℝ) ^ ((n : ℝ) * H2 α) / (n : ℝ) ^ 2 ≤
      c₀ * ((2 : ℝ) ^ ((n : ℝ) * H2 α) / n / (n + 1)) := by
    have h1 : c₀ / 2 * (2 : ℝ) ^ ((n : ℝ) * H2 α) / (n : ℝ) ^ 2 =
        (c₀ * (2 : ℝ) ^ ((n : ℝ) * H2 α)) / (2 * (n : ℝ) ^ 2) := by ring
    have h2 : c₀ * ((2 : ℝ) ^ ((n : ℝ) * H2 α) / n / (n + 1)) =
        (c₀ * (2 : ℝ) ^ ((n : ℝ) * H2 α)) / ((n : ℝ) * (n + 1)) := by
      rw [div_div]; ring
    rw [h1, h2]
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hstep2 : (2 : ℝ) ^ ((n : ℝ) * H2 α) / n / (n + 1) ≤ (Mr n r : ℝ) := by
    calc (2 : ℝ) ^ ((n : ℝ) * H2 α) / n / (n + 1) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 β) / (n + 1) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ (Mr n r : ℝ) := hMlow
  calc c₀ / 2 * (2 : ℝ) ^ ((n : ℝ) * H2 α) / (n : ℝ) ^ 2
      ≤ c₀ * ((2 : ℝ) ^ ((n : ℝ) * H2 α) / n / (n + 1)) := hstep1
    _ ≤ c₀ * (Mr n r : ℝ) := mul_le_mul_of_nonneg_left hstep2 hc₀.le
    _ ≤ T := hT

