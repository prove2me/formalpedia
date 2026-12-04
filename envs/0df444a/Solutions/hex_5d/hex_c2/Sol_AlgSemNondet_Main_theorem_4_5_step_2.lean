-- Prove2me | solution 1 for AlgSemNondet.Main.theorem_4_5_step_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:35:40.866085+00:00
-- url     : https://prove2.me/submissions/3c883690-387d-4668-8ab8-ec45f57e4ead

import Mathlib
import Definitions.hex_e8.hex_03.Def_AlgSemNondet_Main_Incommensurable

open AlgSemNondet.Main

theorem solution :
    Incommensurable ℚ ((Real.sqrt 2 : ℝ) : ℂ) ((Real.sqrt 3 : ℝ) : ℂ) := by
  have h6 : Irrational (Real.sqrt 6) := by norm_num
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  refine ⟨by exact_mod_cast h2.ne', by exact_mod_cast h3.ne', ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hR : (s : ℝ) * Real.sqrt 2 + (t : ℝ) * Real.sqrt 3 = 0 := by
    have : ((((s : ℝ) * Real.sqrt 2 + (t : ℝ) * Real.sqrt 3 : ℝ)) : ℂ) = 0 := by
      rw [← hst]; simp [Rat.smul_def]
    exact_mod_cast this
  have hmul : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key : 2 * (s : ℝ) + (t : ℝ) * Real.sqrt 6 = 0 := by
    rw [← hmul]; linear_combination Real.sqrt 2 * hR - (s : ℝ) * hsq2
  have ht : t = 0 := by
    by_contra ht
    apply h6
    refine ⟨-2 * s / t, ?_⟩
    have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    push_cast
    field_simp
    linarith
  subst ht
  refine ⟨?_, rfl⟩
  have : (s : ℝ) = 0 := by simpa using key
  exact_mod_cast this
