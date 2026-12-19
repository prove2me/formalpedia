-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_le4_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:16:26.415489+00:00
-- url     : https://prove2.me/submissions/220363b4-c319-4c9e-b55a-28dca8062f73

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_67.hex_cf.Thm_PriorAgnosticAgg_RegGen_arith_quartic_sandwich

universe u

namespace PriorAgnosticAgg

namespace A4Sand

lemma pm_bounds (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 4) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (a + b) / 2 ≤ ((a ^ p + b ^ p) / 2) ^ (1 / p) ∧
    ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤ ((a ^ 4 + b ^ 4) / 2) ^ (1 / 4 : ℝ) := by
  obtain ⟨hp1, hp4⟩ := hp
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  set A := (a ^ p + b ^ p) / 2 with hA
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg a0 p
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg b0 p
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  constructor
  · have hconv := (convexOn_rpow hp1).2 (Set.mem_Ici.2 a0) (Set.mem_Ici.2 b0)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hm1 : ((a + b) / 2) ^ p ≤ A := by
      have e1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
      have e2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
      rw [hA, e1, e2]; exact hconv
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (a + b) / 2) p) hm1
      (by positivity : (0:ℝ) ≤ 1 / p)
    rwa [one_div, Real.rpow_rpow_inv (by positivity) hpne, ← one_div] at h
  · set B := (a ^ 4 + b ^ 4) / 2 with hB
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hr : 1 ≤ 4 / p := by rw [le_div_iff₀ hp0]; linarith
    have hconv := (convexOn_rpow hr).2 (Set.mem_Ici.2 hap) (Set.mem_Ici.2 hbp)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have ea : (a ^ p) ^ (4 / p) = a ^ 4 := by
      rw [← Real.rpow_mul a0, mul_div_cancel₀ _ hpne]; exact_mod_cast Real.rpow_natCast a 4
    have eb : (b ^ p) ^ (4 / p) = b ^ 4 := by
      rw [← Real.rpow_mul b0, mul_div_cancel₀ _ hpne]; exact_mod_cast Real.rpow_natCast b 4
    have hm4 : A ^ (4 / p) ≤ B := by
      have e2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
      rw [hA, hB, e2]; rw [ea, eb] at hconv; linarith
    have efA : A ^ (1 / p) = (A ^ (4 / p)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hA0]; congr 1; field_simp
    rw [efA]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hm4 (by norm_num)

end A4Sand

/-- **Power means `M_p`, `1 ≤ p ≤ 4`, are general-minimax.** -/
theorem RegGen_power_mean_le4_eq_aux (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 4) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  refine RegGen_arith_quartic_sandwich _ ?_ (fun a ha b hb => A4Sand.pm_bounds p hp ha hb)
  have hc1 : Continuous fun x : ℝ => x ^ p := Real.continuous_rpow_const hp0
  have hc2 : Continuous fun x : ℝ => x ^ (1 / p) := Real.continuous_rpow_const (by positivity)
  have : Continuous fun z : ℝ × ℝ => ((z.1 ^ p + z.2 ^ p) / 2) ^ (1 / p) :=
    hc2.comp (((hc1.comp continuous_fst).add (hc1.comp continuous_snd)).div_const 2)
  exact this.measurable

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 4) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_power_mean_le4_eq_aux.{u} p hp
