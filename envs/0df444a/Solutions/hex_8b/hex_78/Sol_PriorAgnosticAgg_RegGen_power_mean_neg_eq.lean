-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_neg_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:27:37.84907+00:00
-- url     : https://prove2.me/submissions/e27c54a9-9707-429e-a656-ab85a7696464

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_6c.hex_aa.Thm_PriorAgnosticAgg_RegGen_negquad_arith_sandwich

universe u

namespace PriorAgnosticAgg

namespace M2Cor

lemma neg_bounds (p : ℝ) (hp : p ∈ Set.Icc (-2:ℝ) (-1)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) ≤ ((a ^ p + b ^ p) / 2) ^ (1 / p) ∧
    ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤ (a + b) / 2 := by
  obtain ⟨hp2, hp1⟩ := hp
  set q := -p with hqdef
  have hq1 : 1 ≤ q := by linarith
  have hq2 : q ≤ 2 := by linarith
  have hq0 : 0 < q := by linarith
  set u := a⁻¹ with hu
  set v := b⁻¹ with hv
  have hu0 : 0 < u := inv_pos.2 ha
  have hv0 : 0 < v := inv_pos.2 hb
  have ep : ∀ z : ℝ, 0 < z → z ^ p = z⁻¹ ^ q := by
    intro z hz
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, hqdef, neg_neg]
  rw [ep a ha, ep b hb]
  set B := (u ^ q + v ^ q) / 2 with hB
  have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu0 q
  have hvq : 0 < v ^ q := Real.rpow_pos_of_pos hv0 q
  have hB0 : 0 < B := by rw [hB]; positivity
  have e1 : 1 / p = -(1 / q) := by rw [hqdef]; ring
  rw [e1, Real.rpow_neg hB0.le]
  set m := B ^ (1 / q) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hB0 _
  -- arithmetic mean of u, v ≤ m
  have hconv := (convexOn_rpow hq1).2 (Set.mem_Ici.2 hu0.le) (Set.mem_Ici.2 hv0.le)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hAm : (u + v) / 2 ≤ m := by
    have h1 : ((u + v) / 2) ^ q ≤ B := by
      have e1 : (u + v) / 2 = 1 / 2 * u + 1 / 2 * v := by ring
      have e2 : (u ^ q + v ^ q) / 2 = 1 / 2 * u ^ q + 1 / 2 * v ^ q := by ring
      rw [hB, e1, e2]; exact hconv
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (u + v) / 2) q) h1
      (by positivity : (0:ℝ) ≤ 1 / q)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at h
  -- m ≤ quadratic mean of u, v
  have hr : 1 ≤ 2 / q := by rw [le_div_iff₀ hq0]; linarith
  have hconv2 := (convexOn_rpow hr).2 (Set.mem_Ici.2 huq.le) (Set.mem_Ici.2 hvq.le)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv2
  have e2 : ∀ z : ℝ, 0 < z → (z ^ q) ^ (2 / q) = z ^ 2 := by
    intro z hz
    rw [← Real.rpow_mul hz.le, mul_div_cancel₀ _ hq0.ne']; exact_mod_cast Real.rpow_natCast z 2
  rw [e2 u hu0, e2 v hv0] at hconv2
  have hB2 : B ^ (2 / q) ≤ (u ^ 2 + v ^ 2) / 2 := by
    have e : (u ^ q + v ^ q) / 2 = 1 / 2 * u ^ q + 1 / 2 * v ^ q := by ring
    rw [hB, e]; linarith
  have hm2 : m ^ 2 ≤ (u ^ 2 + v ^ 2) / 2 := by
    have : m ^ 2 = B ^ (2 / q) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; push_cast; ring
    rw [this]; exact hB2
  constructor
  · -- compare squares
    have hL0 : 0 ≤ a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) := by positivity
    have hsq : (a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2))) ^ 2 = 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    have hmi : (m⁻¹) ^ 2 ≥ 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
      have hm2' : (m⁻¹) ^ 2 = 1 / m ^ 2 := by rw [inv_pow, one_div]
      rw [hm2', ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      have : m ^ 2 * (2 * a ^ 2 * b ^ 2) ≤ (u ^ 2 + v ^ 2) / 2 * (2 * a ^ 2 * b ^ 2) :=
        mul_le_mul_of_nonneg_right hm2 (by positivity)
      have e : (u ^ 2 + v ^ 2) / 2 * (2 * a ^ 2 * b ^ 2) = a ^ 2 + b ^ 2 := by
        rw [hu, hv]; field_simp; ring
      nlinarith
    exact (pow_le_pow_iff_left₀ hL0 (inv_pos.2 hm0).le (by norm_num : (2:ℕ) ≠ 0)).1 (by rw [hsq]; linarith)
  · have h1 : m⁻¹ ≤ ((u + v) / 2)⁻¹ := inv_anti₀ (by positivity) hAm
    have h2 : ((u + v) / 2)⁻¹ = 2 * a * b / (a + b) := by rw [hu, hv]; field_simp; ring
    rw [h2] at h1
    have h3 : 2 * a * b / (a + b) ≤ (a + b) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (a - b)]
    linarith

end M2Cor

/-- **Power means `M_p`, `-2 ≤ p ≤ -1`, are general-minimax** (with the value `0` when a report is `0`). -/
theorem RegGen_power_mean_neg_eq_aux (p : ℝ) (hp : p ∈ Set.Icc (-2:ℝ) (-1)) :
    RegGen.{u} (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) := by
  refine RegGen_negquad_arith_sandwich _ ?_ ?_
  · have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    have hM : Measurable fun z : ℝ × ℝ => ((z.1 ^ p + z.2 ^ p) / 2) ^ (1 / p) := by fun_prop
    exact Measurable.ite hS hM measurable_const
  · intro a ha b hb
    split_ifs with h
    · exact M2Cor.neg_bounds p hp h.1 h.2
    · have hab : a * b = 0 := by
        rcases not_and_or.1 h with h' | h'
        · rw [show a = 0 by linarith [ha.1, not_lt.1 h'], zero_mul]
        · rw [show b = 0 by linarith [hb.1, not_lt.1 h'], mul_zero]
      rw [hab, zero_mul]
      exact ⟨le_refl 0, by linarith [ha.1, hb.1]⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : p ∈ Set.Icc (-2:ℝ) (-1)) :
    RegGen.{u} (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) :=
  RegGen_power_mean_neg_eq_aux.{u} p hp
