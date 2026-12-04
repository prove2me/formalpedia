-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T15:52:29.109181+00:00
-- url     : https://prove2.me/submissions/e60c7edf-33dd-4378-9011-53a254fe0b9b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_98.hex_cc.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_finite
import Theorems.hex_26.hex_48.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_top
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (d : EReal),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => ((β ^ 2 * G β - β * f 0 : ℝ) : EReal)) atTop (𝓝 d) →
  Kyprianou.Ch08.HasExtendedRightSlope f d := by
  intro f β₀ G d hnn hcont hmono hLap hT
  -- The real expression `β ^ 2 * G β - β * f 0` is nonnegative for all large β:
  -- monotonicity gives `f x ≥ f 0` on `Ioi 0`, hence `G β ≥ f 0 / β`.
  have hge : ∀ β : ℝ, max β₀ 0 < β → 0 ≤ β ^ 2 * G β - β * f 0 := by
    intro β hβ
    have hβ0 : β₀ < β := lt_of_le_of_lt (le_max_left _ _) hβ
    have hβpos : 0 < β := lt_of_le_of_lt (le_max_right _ _) hβ
    obtain ⟨hint, hGeq⟩ := hLap β hβ0
    have hexp : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) ∂volume) = β⁻¹ := by
      have h1 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) ∂volume)
          = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(β * x)) ∂volume := by
        simp only [neg_mul]
      rw [h1, integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 hβpos]
      simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]
    have hIntExp : IntegrableOn (fun x : ℝ => Real.exp (-β * x)) (Set.Ioi (0 : ℝ)) volume :=
      exp_neg_integrableOn_Ioi 0 hβpos
    have hconst : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f 0 ∂volume) = f 0 / β := by
      rw [integral_mul_const, hexp, div_eq_mul_inv, mul_comm]
    have hle : f 0 / β ≤ G β := by
      rw [← hconst, ← hGeq]
      apply setIntegral_mono_on (hIntExp.mul_const (f 0)) hint measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := Set.mem_Ioi.1 hx
      exact mul_le_mul_of_nonneg_left
        (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx0.le) hx0.le) (Real.exp_pos _).le
    have h1 : f 0 ≤ β * G β := by
      rw [div_le_iff₀ hβpos] at hle
      linarith [hle]
    have h2 : β ^ 2 * G β - β * f 0 = β * (β * G β - f 0) := by ring
    rw [h2]
    exact mul_nonneg hβpos.le (sub_nonneg.2 h1)
  by_cases htop : d = ⊤
  · subst htop
    exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_top
      f β₀ G hnn hcont hmono hLap hT
  by_cases hbot : d = ⊥
  · subst hbot
    exfalso
    have hlt : ∀ᶠ β in atTop, ((β ^ 2 * G β - β * f 0 : ℝ) : EReal) < (0 : ℝ) :=
      (EReal.tendsto_nhds_bot_iff_real.1 hT) 0
    obtain ⟨β, hβ1, hβ2⟩ := (hlt.and (eventually_ge_atTop (max β₀ 0 + 1))).exists
    have hβ3 : max β₀ 0 < β := by linarith
    have hnnβ := hge β hβ3
    rw [EReal.coe_lt_coe_iff] at hβ1
    linarith
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, (L : EReal) = d := ⟨d.toReal, EReal.coe_toReal htop hbot⟩
    rw [← hL]
    apply Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_finite
      f β₀ G L hnn hcont hmono hLap
    rw [← hL] at hT
    exact EReal.tendsto_coe.1 hT
