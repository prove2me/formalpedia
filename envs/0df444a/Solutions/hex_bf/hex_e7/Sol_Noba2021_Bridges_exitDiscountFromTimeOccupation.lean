-- Prove2me | solution 1 for Noba2021.Bridges.exitDiscountFromTimeOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:43:30.570921+00:00
-- url     : https://prove2.me/submissions/dee1bbdf-339a-4876-b3b4-bddc31a4bf20

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0<q) (T : WithTop ℝ≥0) :
    disc q T=1-q*(∫ t in {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0)<T},
      Real.exp (-q*t) ∂(volume : Measure ℝ)) := by
  cases T with
  | top =>
    have hset : {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0)<⊤}=Ici 0 := by
      ext t
      simp only [mem_setOf_eq,mem_Ici,WithTop.coe_lt_top, and_true]
    rw [hset,integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_neg_of_pos hq)]
    simp only [disc,if_true,mul_zero,Real.exp_zero,div_neg]
    field_simp
    ring
  | coe s =>
    have hset : {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0)<(s:WithTop ℝ≥0)}=Ico 0 (s:ℝ) := by
      ext t
      constructor
      · rintro ⟨ht,hT⟩
        exact ⟨ht,by
          have H := NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hT)
          simpa [Real.coe_toNNReal _ ht] using H⟩
      · rintro ⟨ht,hT⟩
        exact ⟨ht,WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal _ ht] using hT))⟩
    rw [hset,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le s.coe_nonneg]
    have hE := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (c := -q) (a := 0) (b := (s:ℝ))
    rw [integral_exp, mul_zero, Real.exp_zero] at hE
    simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe,mul_zero,Real.exp_zero]
    linarith
