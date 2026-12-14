-- Prove2me | solution 1 for ClimateImpact.Interaction.stage_nash_iff_foc
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:05.11038+00:00
-- url     : https://prove2.me/submissions/fd3427c1-ac20-4a65-ba91-4780cc104249

import Mathlib
import Definitions.hex_79.hex_9a.Def_ClimateImpact_Interaction_TimeFactors
import Definitions.hex_3d.hex_6d.Def_ClimateImpact_Interaction_Game

open ClimateImpact.Interaction

private lemma quadratic_no_gain (x b a : ℝ) (ha : 0 < a) :
    (∀ z : ℝ, (z - x) * (b - a * (z - x)) ≤ 0) ↔ b = 0 := by
  constructor
  · intro h
    have hmax := h (x + b / (2 * a))
    rw [add_sub_cancel_left] at hmax
    have hsq : b ^ 2 ≤ 0 := calc
      b ^ 2 = (4 * a) * (b / (2 * a) * (b - a * (b / (2 * a)))) := by
        field_simp
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hmax
    exact by_contra fun hb => (sq_pos_of_ne_zero hb).not_ge hsq
  · rintro rfl z
    calc
      (z - x) * (0 - a * (z - x)) = -(a * (z - x) ^ 2) := by ring
      _ ≤ 0 := neg_nonpos.mpr (by positivity)

private lemma positive_weight (ρ T t α k kc : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) (hα : 0 < α) (hk : 0 < k) (hkc : 0 < kc) :
    0 < betaC ρ T t * kc + α * beta ρ T t * k := by
  have hT' : Real.exp (-(ρ * T)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hρ hT))
  have ht' : Real.exp (-(ρ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ.le ht.1))
  have hmono : Real.exp (-(ρ * T)) ≤ Real.exp (-(ρ * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 hρ.le))
  have hd := sub_pos.mpr hT'
  unfold betaC beta
  rcases hmono.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos (sub_pos.mpr h) hd) hkc)
      (mul_nonneg (mul_nonneg hα.le (div_nonneg (sub_nonneg.mpr ht') hd.le)) hk.le)
  · rw [← h, sub_self, zero_div, zero_mul, zero_add]
    exact mul_pos (mul_pos hα (div_pos hd hd)) hk

theorem solution (n : ℕ) (hn : 0 < n) (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (κ κc κ₀ κc₀ : ℝ → ℝ) (hκ : ∀ t ∈ Set.Icc 0 T, 0 < κ t)
    (hκc : ∀ t ∈ Set.Icc 0 T, 0 < κc t)
    (c : Fin n → ℝ → ℝ) (hc : ∀ i, ∀ t ∈ Set.Icc 0 T, 0 ≤ c i t)
    (ε : ℝ) (hε : 0 ≤ ε) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ∀ x : Fin n → ℝ, IsStageNash ρ T α κ κc κ₀ κc₀ c ε t x ↔
      ∀ i, x i = noInt ρ T α κ κc c t i - ε / (2 * n) * (∑ j, x j + x i) := by
  intro x
  let D := betaC ρ T t * κc t + α * beta ρ T t * κ t
  have hD : 0 < D := positive_weight ρ T t α (κ t) (κc t) hρ hT ht hα0 (hκ t ht) (hκc t ht)
  let a := D / 2 * (1 + ε / n)
  have ha : 0 < a := by unfold a; positivity
  unfold IsStageNash
  refine forall_congr' fun i => ?_
  let b := c i t - (x i + ε / (2 * n) * ((∑ j, x j) + x i)) * D
  have hdiff (z : ℝ) :
      stagePayoff ρ T α κ κc κ₀ κc₀ c ε t i (Function.update x i z) -
        stagePayoff ρ T α κ κc κ₀ κc₀ c ε t i x =
      (z - x i) * (b - a * (z - x i)) := by
    have hsum : (∑ j, Function.update x i z j) = (∑ j, x j) + z - x i := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      linarith only [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
    unfold stagePayoff interExt avg b a D
    rw [Function.update_self, hsum, div_mul_eq_div_div]
    ring
  trans ∀ z : ℝ, (z - x i) * (b - a * (z - x i)) ≤ 0
  · refine forall_congr' fun z => ?_
    rw [← sub_nonpos, hdiff]
  rw [quadratic_no_gain _ _ _ ha, show noInt ρ T α κ κc c t i = c i t / D from rfl,
    eq_sub_iff_add_eq, eq_div_iff hD.ne']
  exact sub_eq_zero.trans eq_comm
