-- Prove2me | solution 1 for DetSpectralSparsify.Dense.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:06.905188+00:00
-- url     : https://prove2.me/submissions/8dffabb6-37e5-4717-9cb9-01c40705ba1e

import Definitions.hex_d2.hex_8a.Def_DetSpectralSparsify_Dense_MatrixChernoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
open Filter Topology DetSpectralSparsify.Dense

private lemma alpha_two (r : ℕ) : alphaSeq 2 r = 2 := by
  induction r with
  | zero => rfl
  | succ r ih => norm_num [alphaSeq, ih]

private lemma rational_step (q : ℝ) (hq : 0 < q) :
    3 - 1 / (2 + 1 / q - 1) = 2 + 1 / (q + 1) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hq1 : q + 1 ≠ 0 := by linarith
  have he : 2 + 1 / q - 1 = (q + 1) / q := by
    field_simp [hq0] <;> ring
  rw [he, one_div_div]
  field_simp [hq1] <;> ring

private lemma alpha_closed_inv (a : ℝ) (ha : 2 < a) (r : ℕ) :
    alphaSeq a r = 2 + 1 / ((r : ℝ) + 1 / (a - 2)) := by
  have hd : 0 < a - 2 := sub_pos.mpr ha
  induction r with
  | zero => simp [alphaSeq] <;> ring
  | succ r ih =>
      rw [alphaSeq, ih, rational_step _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg r) (one_div_pos.mpr hd))]
      congr 2
      push_cast
      ring

private lemma alpha_closed (a : ℝ) (ha : 2 ≤ a) (r : ℕ) :
    alphaSeq a r = 2 + (a - 2) / (1 + (r : ℝ) * (a - 2)) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    simp [alpha_two]
  · rw [alpha_closed_inv a h r]
    have hdpos : 0 < a - 2 := sub_pos.mpr h
    have hd : a - 2 ≠ 0 := ne_of_gt hdpos
    have hq : (r : ℝ) + 1 / (a - 2) ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg r) (one_div_pos.mpr (sub_pos.mpr h)))
    have hb : 1 + (r : ℝ) * (a - 2) ≠ 0 := by positivity
    field_simp [hd, hq, hb] <;> ring

private lemma alpha_strictAnti (a : ℝ) (ha : 2 < a) : StrictAnti (alphaSeq a) := by
  apply strictAnti_nat_of_succ_lt
  intro r
  rw [alpha_closed_inv a ha (r + 1), alpha_closed_inv a ha r]
  apply add_lt_add_of_le_of_lt (le_refl (2 : ℝ))
  apply div_lt_div_of_pos_left (by norm_num)
  · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg r) (one_div_pos.mpr (sub_pos.mpr ha))
  · push_cast
    linarith

private lemma alpha_tendsto (a : ℝ) (ha : 2 ≤ a) :
    Tendsto (alphaSeq a) atTop (nhds 2) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    have he : alphaSeq 2 = (fun _ : ℕ => (2 : ℝ)) := funext alpha_two
    rw [he]
    exact tendsto_const_nhds
  · have ht : Tendsto (fun r : ℕ => (r : ℝ) + 1 / (a - 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 / (a - 2)) tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1 / (a - 2))) atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht
    have he : alphaSeq a = (fun r : ℕ => 2 + 1 / ((r : ℝ) + 1 / (a - 2))) :=
      funext (alpha_closed_inv a h)
    rw [he]
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2)).add hi

private lemma alpha_power_bound (a : ℝ) (ha : 2 ≤ a) (n r : ℕ)
    (hlog : Real.log n ≤ r) :
    (n : ℝ) ^ alphaSeq a r ≤ Real.exp 1 * (n : ℝ) ^ 2 := by
  have hd : 0 ≤ a - 2 := sub_nonneg.mpr ha
  have hb : 0 < 1 + (r : ℝ) * (a - 2) := by positivity
  by_cases hn : n = 0
  · subst n
    have hp : 0 < alphaSeq a r := by
      rw [alpha_closed a ha r]
      positivity
    simp [Real.zero_rpow (ne_of_gt hp)]
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hm : Real.log n * (a - 2) ≤ (r : ℝ) * (a - 2) :=
      mul_le_mul_of_nonneg_right hlog hd
    have hfrac : (Real.log n * (a - 2)) / (1 + (r : ℝ) * (a - 2)) ≤ 1 :=
      (div_le_one hb).mpr (by linarith)
    have hexp : Real.log n * alphaSeq a r ≤ 1 + Real.log n * 2 := by
      rw [alpha_closed a ha r]
      calc
        Real.log n * (2 + (a - 2) / (1 + (r : ℝ) * (a - 2))) =
            Real.log n * 2 + (Real.log n * (a - 2)) / (1 + (r : ℝ) * (a - 2)) := by ring
        _ ≤ 1 + Real.log n * 2 := by linarith
    calc
      (n : ℝ) ^ alphaSeq a r = Real.exp (Real.log n * alphaSeq a r) :=
        Real.rpow_def_of_pos hnpos _
      _ ≤ Real.exp (1 + Real.log n * 2) := Real.exp_le_exp.mpr hexp
      _ = Real.exp 1 * (n : ℝ) ^ 2 := by
        rw [Real.exp_add, ← Real.rpow_def_of_pos hnpos, Real.rpow_two]

theorem solution :
    (∀ α₀ : ℝ, 2 < α₀ →
      (∀ r : ℕ, alphaSeq α₀ r = 2 + 1 / (r + 1 / (α₀ - 2))) ∧
      StrictAnti (alphaSeq α₀) ∧
      Filter.Tendsto (alphaSeq α₀) Filter.atTop (nhds 2) ∧
      ∀ (n r : ℕ), Real.log n ≤ r → (n : ℝ) ^ alphaSeq α₀ r ≤ Real.exp 1 * (n : ℝ) ^ 2) ∧
    (∀ α₀ : ℝ, 2 ≤ α₀ →
      (∀ r : ℕ, alphaSeq α₀ r = 2 + (α₀ - 2) / (1 + r * (α₀ - 2))) ∧
      Antitone (alphaSeq α₀) ∧
      Filter.Tendsto (alphaSeq α₀) Filter.atTop (nhds 2) ∧
      ∀ (n r : ℕ), Real.log n ≤ r → (n : ℝ) ^ alphaSeq α₀ r ≤ Real.exp 1 * (n : ℝ) ^ 2) := by
  constructor
  · intro a ha
    exact ⟨alpha_closed_inv a ha, alpha_strictAnti a ha,
      alpha_tendsto a ha.le, alpha_power_bound a ha.le⟩
  · intro a ha
    refine ⟨alpha_closed a ha, ?_, alpha_tendsto a ha, alpha_power_bound a ha⟩
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      intro i j hij
      simp only [alpha_two, le_refl]
    · exact (alpha_strictAnti a h).antitone
