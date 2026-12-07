-- Prove2me | solution 1 for SignOpNorm.thm1_k0_test_functions
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T18:44:19.365283+00:00
-- url     : https://prove2.me/submissions/69ddb9d3-bee4-41bd-9c65-3dc02d49f27f

import Definitions.hex_62.hex_87.Def_SignOpNorm_TestFunctions
import Theorems.hex_e6.hex_02.Thm_SignOpNorm_lemma2_reduction_to_h
open SignOpNorm

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    IsCk 0 (gTest n) ∧ (∀ x : ℝ, gTest n (-x) = -gTest n x) ∧
    (∀ x ∈ I, |gTest n x| ≤ 1) ∧ gTest n 1 = 1 ∧ normCk 0 (gTest n) = 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, hfun (gTest n) x = min 2 (2 * (n : ℝ) * x)) ∧
    J (gTest n) = 2 - 1 / (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hg : ∀ x, gTest n x = max (-1) (min 1 ((n : ℝ) * x)) := fun x => rfl
  -- continuity
  have hcont : Continuous (gTest n) := by
    show Continuous (fun x : ℝ => max (-1) (min 1 ((n : ℝ) * x)))
    exact continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hCk : IsCk 0 (gTest n) := by
    show ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) (gTest n) I
    exact contDiffOn_zero.mpr hcont.continuousOn
  -- oddness
  have hodd : ∀ x : ℝ, gTest n (-x) = -gTest n x := by
    intro x
    rw [hg, hg, mul_neg]
    generalize (n : ℝ) * x = y
    simp only [max_def, min_def]
    split_ifs <;> linarith
  -- |g_n| ≤ 1
  have hbound : ∀ x ∈ I, |gTest n x| ≤ 1 := by
    intro x _
    rw [hg]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  -- g_n(1) = 1
  have h1 : gTest n 1 = 1 := by
    rw [hg, mul_one, min_eq_left hn', max_eq_right (by norm_num)]
  -- N_0(g_n) = 1
  have hN : normCk 0 (gTest n) = 1 := by
    have hfun0 : (fun y => |iderivI 0 (gTest n) y|) = fun y => |gTest n y| := by
      funext y
      simp [iderivI, iteratedDerivWithin_zero]
    unfold normCk
    rw [Finset.sum_range_one]
    unfold supNormDeriv
    rw [hfun0]
    apply IsGreatest.csSup_eq
    refine ⟨⟨1, ⟨by norm_num, le_refl _⟩, by show |gTest n 1| = 1; rw [h1]; norm_num⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hbound x hx
  -- h_{g_n}(x) = min(2, 2nx) on [0,1]
  have hform : ∀ x ∈ Set.Icc (0 : ℝ) 1, hfun (gTest n) x = min 2 (2 * (n : ℝ) * x) := by
    intro x hx
    unfold hfun
    rw [hodd, hg]
    have hy : 0 ≤ (n : ℝ) * x := mul_nonneg hnpos.le hx.1
    have hmax : max (-1) (min 1 ((n : ℝ) * x)) = min 1 ((n : ℝ) * x) :=
      max_eq_right (by have := le_min (show (0 : ℝ) ≤ 1 by norm_num) hy; linarith)
    rw [hmax]
    rcases le_total 1 ((n : ℝ) * x) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
      ring
  -- J(g_n) = ∫_0^1 min(2, 2nx) dx = 2 - 1/n
  have hJ : J (gTest n) = 2 - 1 / (n : ℝ) := by
    rw [(lemma2_reduction_to_h (gTest n) hcont.continuousOn).2.2.2]
    have hcongr : ∫ x in (0 : ℝ)..1, hfun (gTest n) x =
        ∫ x in (0 : ℝ)..1, min 2 (2 * (n : ℝ) * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hform x hx
    rw [hcongr]
    have hc0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hc1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnpos]
      exact hn'
    have hcm : Continuous (fun x : ℝ => min 2 (2 * (n : ℝ) * x)) :=
      continuous_const.min (continuous_const.mul continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcm.intervalIntegrable 0 (1 / (n : ℝ))) (hcm.intervalIntegrable (1 / (n : ℝ)) 1)]
    have hA : ∫ x in (0 : ℝ)..(1 / (n : ℝ)), min 2 (2 * (n : ℝ) * x) =
        ∫ x in (0 : ℝ)..(1 / (n : ℝ)), 2 * (n : ℝ) * x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hc0] at hx
      have hxn : x * (n : ℝ) ≤ 1 := (le_div_iff₀ hnpos).mp hx.2
      exact min_eq_right (by linarith)
    have hB : ∫ x in (1 / (n : ℝ))..1, min 2 (2 * (n : ℝ) * x) =
        ∫ _ in (1 / (n : ℝ))..1, (2 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hc1] at hx
      have hxn : 1 ≤ x * (n : ℝ) := (div_le_iff₀ hnpos).mp hx.1
      exact min_eq_left (by linarith)
    rw [hA, hB, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    ring
  exact ⟨hCk, hodd, hbound, h1, hN, hform, hJ⟩
