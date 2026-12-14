-- Prove2me | solution 1 for FasterRandDD.proposition_S2
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T04:16:38.633396+00:00
-- url     : https://prove2.me/submissions/35b50060-f8a1-4539-85c6-a0401a36b749

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution

open MeasureTheory
open FasterRandDD

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (V : ℝ → H →L[ℂ] H) (T : ℝ) (hT : 0 ≤ T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hST : ria V T = 0)
    (hsym : ∀ t ∈ Set.Icc (0 : ℝ) T, V t = V (T - t)) :
    ∫ t in (0 : ℝ)..T, V t * ria V t = 0 := by
  have anti (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ria V (T-t) = -ria V t := by
    have l := sub_nonneg.mpr ht.2
    have r := sub_le_self T ht.1
    have left : IntervalIntegrable V volume 0 (T-t) := hVint.mono_set (by
      rw [Set.uIcc_of_le l, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc le_rfl r)
    have right : IntervalIntegrable V volume (T-t) T := hVint.mono_set (by
      rw [Set.uIcc_of_le r, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc l le_rfl)
    have e : ria V t = ∫ u in (T-t)..T, V u := by
      have m := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) V T
      rw [sub_zero] at m
      refine Eq.trans (intervalIntegral.integral_congr ?_) m
      rw [Set.uIcc_of_le ht.1]
      exact fun u hu => hsym u ⟨hu.1,hu.2.trans ht.2⟩
    rw [e, ← add_eq_zero_iff_eq_neg]
    exact (intervalIntegral.integral_add_adjacent_intervals left right).trans hST
  let f := fun t => V t * ria V t
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) f T
  rw [sub_self,sub_zero] at e
  have z : (∫ t in (0:ℝ)..T, f t) = -(∫ t in (0:ℝ)..T, f t) := by
    refine e.symm.trans ?_
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hT]
    intro t ht
    simp only [f,anti t ht, ← hsym t ht,mul_neg]
  have h : (2 : ℝ) • (∫ t in (0:ℝ)..T, f t) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr z
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
