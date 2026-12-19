-- Prove2me | solution 1 for ChoresWMMS.ELB.family_factors_below_e
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:29:17.744756+00:00
-- url     : https://prove2.me/submissions/e5c92762-a890-47cc-aaea-bd964ec8f33e

import Theorems.hex_45.hex_34.Thm_ChoresWMMS_ELB_theorem_5_2
import Theorems.hex_5a.hex_67.Thm_ChoresWMMS_ELB_gamma_family_tends_to_e

open ChoresWMMS ChoresWMMS.ELB

theorem solution :
    (∀ (t : ℕ), 4 ≤ t → ∀ (K : ℕ) [NeZero K], t + 1 ≤ K →
      sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} < Real.exp 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (t K : ℕ) (_ : NeZero K), 4 ≤ t ∧ t + 1 ≤ K ∧
      Real.exp 1 - ε < sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A}) := by
  constructor
  · intro t ht K _ hK
    have hu := (theorem_5_2 t ht K hK).2.2.2.2.2
    refine lt_of_le_of_lt hu ?_
    have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hx : (1 : ℝ) / t ≠ 0 := by positivity
    have hlt : g t < Real.exp (1 / t) := by
      unfold g; have := Real.add_one_lt_exp hx; linarith
    have hg0 : 0 ≤ g t := by unfold g; positivity
    have hn : t - 1 ≠ 0 := by omega
    calc g t ^ (t - 1) < Real.exp (1 / t) ^ (t - 1) := pow_lt_pow_left₀ hlt hg0 hn
      _ = Real.exp ((t - 1 : ℕ) * (1 / t)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        have : ((t - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
        rw [mul_one_div, div_le_one htpos]; exact this
  · intro ε hε
    obtain ⟨T, hT⟩ := gamma_family_tends_to_e ε hε
    set t := max T 4 with htdef
    have h4 : 4 ≤ t := le_max_right _ _
    have : NeZero (t ^ 2) := ⟨by positivity⟩
    refine ⟨t, t ^ 2, inferInstance, h4, by nlinarith, ?_⟩
    have := hT t (le_max_left _ _)
    rw [abs_sub_lt_iff] at this
    linarith [this.2]
