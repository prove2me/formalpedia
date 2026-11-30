-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_seed_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:15.704018+00:00
-- url     : https://prove2.me/submissions/97ad80a7-a934-410a-a952-1191fe57312e

import Definitions.hex_02.hex_cd.Def_MLAMaxDelay_RandomizedTimer_RandomLaw

open MeasureTheory MLAMaxDelay.RandomizedTimer

namespace RC_MSS

lemma e_gt : 0 < Real.exp 1 - 1 := by
  have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith

lemma seg (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ x in Set.Icc (0:ℝ) b, ENNReal.ofReal (Real.exp x / (Real.exp 1 - 1)) =
      ENNReal.ofReal ((Real.exp b - 1) / (Real.exp 1 - 1)) := by
  have hc : Continuous (fun x : ℝ => Real.exp x / (Real.exp 1 - 1)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_div, integral_exp, Real.exp_zero]
  · filter_upwards with x
    have := e_gt
    simp only [Pi.zero_apply]
    positivity

end RC_MSS

open RC_MSS in
theorem solution :
    IsProbabilityMeasure seedLaw ∧
    ∀ x : ℝ, seedLaw (Set.Iic x) = ENNReal.ofReal (seedCDF x) := by
  have hd : 0 < Real.exp 1 - 1 := e_gt
  constructor
  · constructor
    unfold seedLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, seg 1 zero_le_one,
      div_self hd.ne', ENNReal.ofReal_one]
  · intro x
    unfold seedLaw seedCDF
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    by_cases hx0 : x < 0
    · have : Set.Iic x ∩ Set.Icc (0:ℝ) 1 = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2; linarith
      rw [this, Measure.restrict_empty, lintegral_zero_measure, if_pos hx0, ENNReal.ofReal_zero]
    · rw [if_neg hx0]
      by_cases hx1 : 1 < x
      · have : Set.Iic x ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · intro h; exact h.2
          · intro h; exact ⟨by linarith [h.2], h⟩
        rw [this, if_pos hx1, seg 1 zero_le_one, div_self hd.ne']
      · have : Set.Iic x ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 x := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · intro h; exact ⟨h.2.1, h.1⟩
          · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
        rw [this, if_neg hx1, seg x (not_lt.1 hx0)]
