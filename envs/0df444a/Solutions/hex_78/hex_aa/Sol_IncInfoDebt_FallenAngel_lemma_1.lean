-- Prove2me | solution 1 for IncInfoDebt.FallenAngel.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:38:59.029489+00:00
-- url     : https://prove2.me/submissions/92b13235-b601-4527-8dd2-5d7de7ed0337

import Mathlib
import Definitions.hex_08.hex_2e.Def_IncInfoDebt_FallenAngel_Model

namespace IncInfoDebt.FallenAngel
open MeasureTheory Set

lemma gauss_int_Ioi (s c : ℝ) (hs : 0 < s) :
    ∫ y in Ioi (0:ℝ), Real.exp (-(1 / (2 * s ^ 2)) * (y - c) ^ 2)
      = s * ∫ z in Iic (c / s), Real.exp (-z ^ 2 / 2) := by
  have h1 : ∫ y in Ioi (0:ℝ), Real.exp (-(1 / (2 * s ^ 2)) * (y - c) ^ 2)
      = ∫ y in Ioi (-c), Real.exp (-(1 / (2 * s ^ 2)) * y ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    rw [← integral_sub_right_eq_self
      (Set.indicator (Ioi (-c)) (fun y => Real.exp (-(1 / (2 * s ^ 2)) * y ^ 2))) c]
    congr 1; ext y
    simp only [indicator, mem_Ioi]
    by_cases h : 0 < y
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (by linarith)]
  have h2 := integral_comp_mul_left_Ioi' (fun x => Real.exp (-(1 / (2 * s ^ 2)) * x ^ 2)) (-c / s) hs
  have h3 : s * (-c / s) = -c := by field_simp
  rw [h3] at h2
  rw [h1, ← h2]
  have h4 : ∀ z : ℝ, Real.exp (-(1 / (2 * s ^ 2)) * (s * z) ^ 2) = Real.exp (-z ^ 2 / 2) := by
    intro z; congr 1; field_simp
  simp_rw [h4]
  have h5 := integral_comp_neg_Iic (c / s) (fun z => Real.exp (-z ^ 2 / 2))
  simp only [neg_sq] at h5
  rw [h5, neg_div]
  simp [smul_eq_mul]



lemma gauss_integrable (s c : ℝ) (hs : 0 < s) :
    Integrable (fun y : ℝ => Real.exp (-(1 / (2 * s ^ 2)) * (y - c) ^ 2)) := by
  have := (integrable_exp_neg_mul_sq (b := 1 / (2 * s ^ 2)) (by positivity)).comp_sub_right c
  exact this

lemma freeDensity_eq (σ m L x y : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    freeDensity σ m L x y = 1 / Real.sqrt (2 * Real.pi) / Real.sqrt (σ ^ 2 * L) *
      Real.exp (-(1 / (2 * Real.sqrt (σ ^ 2 * L) ^ 2)) * (y - (x + m * L)) ^ 2) := by
  unfold freeDensity
  have h1 : Real.sqrt (2 * Real.pi * σ ^ 2 * L) = Real.sqrt (2 * Real.pi) * Real.sqrt (σ ^ 2 * L) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h2 : Real.sqrt (σ ^ 2 * L) ^ 2 = σ ^ 2 * L := Real.sq_sqrt (by positivity)
  rw [h1, h2, div_div]
  congr 2
  · ring

lemma int_free (σ m L x : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    ∫ y in Ioi (0:ℝ), freeDensity σ m L x y = N ((x + m * L) / Real.sqrt (σ ^ 2 * L)) := by
  have hs : 0 < Real.sqrt (σ ^ 2 * L) := Real.sqrt_pos.2 (by positivity)
  simp_rw [freeDensity_eq σ m L x _ hσ hL]
  rw [integral_const_mul, gauss_int_Ioi _ _ hs]
  unfold N BlackScholesModel.stdNormalCDF
  field_simp

lemma intble_free (σ m L x : ℝ) (hσ : 0 < σ) (hL : 0 < L) :
    IntegrableOn (fun y => freeDensity σ m L x y) (Ioi (0:ℝ)) := by
  have hs : 0 < Real.sqrt (σ ^ 2 * L) := Real.sqrt_pos.2 (by positivity)
  simp_rw [freeDensity_eq σ m L x _ hσ hL]
  exact ((gauss_integrable _ _ hs).const_mul _).integrableOn

lemma kernel_pos (σ m L a y : ℝ) (hσ : 0 < σ) (hL : 0 < L) (ha : 0 < a) (hy : 0 < y) :
    0 < killedKernel σ m L a y := by
  unfold killedKernel freeDensity
  have key : Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - a - m * L) ^ 2) =
      Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) * Real.exp (-(2 * a * m / σ ^ 2))
        * Real.exp (2 * a * y / (σ ^ 2 * L)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [key]
  have h1 : 1 < Real.exp (2 * a * y / (σ ^ 2 * L)) := Real.one_lt_exp_iff.2 (by positivity)
  have hK : 0 < 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) := by positivity
  have hE := Real.exp_pos (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2)
  have hF := Real.exp_pos (-(2 * a * m / σ ^ 2))
  have : 1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2) * Real.exp (-(2 * a * m / σ ^ 2)) *
        Real.exp (2 * a * y / (σ ^ 2 * L))) -
      Real.exp (-(2 * a * m / σ ^ 2)) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) *
        Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2)) =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * L) * Real.exp (-(1 / (2 * σ ^ 2 * L)) * (y - -a - m * L) ^ 2)
        * Real.exp (-(2 * a * m / σ ^ 2))) * (Real.exp (2 * a * y / (σ ^ 2 * L)) - 1) := by ring
  simp only [neg_neg, sub_neg_eq_add] at *
  rw [this]
  apply mul_pos (by positivity) (by linarith)

theorem lemma_1_aux (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), killedDensity σ m L a y) = survival σ m L a ∧
    0 < survival σ m L a := by
  obtain ⟨hσ, hL⟩ := hP
  have hEq : ∫ y in Set.Ioi (0 : ℝ), killedDensity σ m L a y
      = ∫ y in Set.Ioi (0 : ℝ), killedKernel σ m L a y := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    simp only [killedDensity]
    rw [if_pos ⟨hy, ha⟩]
  have hInt : ∫ y in Set.Ioi (0 : ℝ), killedKernel σ m L a y = survival σ m L a := by
    unfold killedKernel
    rw [integral_sub (intble_free σ m L a hσ hL) ((intble_free σ m L (-a) hσ hL).const_mul _),
      integral_const_mul, int_free σ m L a hσ hL, int_free σ m L (-a) hσ hL]
    unfold survival
    rw [if_pos ha]
  have hpos : 0 < ∫ y in Set.Ioi (0 : ℝ), killedKernel σ m L a y := by
    have hint : IntegrableOn (fun y => killedKernel σ m L a y) (Ioi (0:ℝ)) :=
      (intble_free σ m L a hσ hL).sub ((intble_free σ m L (-a) hσ hL).const_mul _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (fun y => killedKernel σ m L a y) ∩ Ioi 0 = Ioi 0 := by
        ext y; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h => h.2, fun h => ⟨(kernel_pos σ m L a y hσ hL ha h).ne', h⟩⟩
      show 0 < volume (Function.support (fun y => killedKernel σ m L a y) ∩ Ioi 0)
      rw [this]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (kernel_pos σ m L a y hσ hL ha hy).le
    · exact hint
  exact ⟨hEq.trans hInt, hInt ▸ hpos⟩

end IncInfoDebt.FallenAngel

open IncInfoDebt.FallenAngel MeasureTheory

theorem solution (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), killedDensity σ m L a y) = survival σ m L a ∧
    0 < survival σ m L a := lemma_1_aux σ m L a hP ha
