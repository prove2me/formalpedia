-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.runningSupDiscountBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:59:43.950119+00:00
-- url     : https://prove2.me/submissions/66d344fa-1191-4e1d-b648-4dc2de9ed2e6

import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_b8.hex_fb.Thm_Renaud2019_Parisian_Bridges_geometricRecordBound
import Theorems.hex_67.hex_af.Thm_AvramDividend_Classical_runningSup_full_stopped_reward_le_killed_record_tsum
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (hroot : 0 < phi L q) :
    (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t))
      ∂dividendMeasure (runningSup L) ω ∂P) ≤ ENNReal.ofReal (1/phi L q) := by
  apply Bridges.geometricRecordBound (phi L q) hroot
  intro s hs
  let a (n : ℕ) := (n : ℝ)*s
  let τ (n : ℕ) := twoSidedExitUpTime L (a n)
  let f (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    if τ n ω < ⊤ then ENNReal.ofReal (s*Real.exp (-(q*(τ n ω).toReal))) else 0
  have hmτ (n : ℕ) : Measurable (τ n) :=
    (chat03_both_named_passage_clocks_measurable L 0 (a n)).1
  have hmf (n : ℕ) : Measurable (f n) := by
    unfold f
    exact (((measurable_const.mul
      ((measurable_const.mul (hmτ n).ennreal_toReal).neg.exp))).ennreal_ofReal).ite
      (measurableSet_lt (hmτ n) measurable_const) measurable_const
  have hfor (ω : Ω) :
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t))
        ∂dividendMeasure (runningSup L) ω) ≤ ∑' k, f k ω := by
    have H := runningSup_full_stopped_reward_le_killed_record_tsum L ω ⊤ q s hq hs
    have hp : paymentTimes (⊤ : ℝ≥0∞) = Ici (0 : ℝ) := by
      ext t
      simp [paymentTimes, ENNReal.ofReal_lt_top]
    simpa only [hp, neg_mul, f, τ, a] using H
  refine (lintegral_mono hfor).trans ?_
  rw [lintegral_tsum (fun n => (hmf n).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro n
  have ha : 0 ≤ a n := mul_nonneg (Nat.cast_nonneg _) hs.le
  have ht : ∀ ω, τ n ω = firstUp L 0 (a n) ω := by
    intro ω
    simp [τ, firstUp, ha, sub_zero, twoSidedExitUpTimeCorrected, twoSidedExitUpTime]
  have hval (ω : Ω) :
      f n ω = ENNReal.ofReal s * finiteDiscount q (firstUp L 0 (a n) ω) := by
    rw [← ht]
    unfold f finiteDiscount
    by_cases h : τ n ω = ⊤
    · simp [h]
    · have hlt : τ n ω < ⊤ := lt_top_iff_ne_top.mpr h
      rw [if_pos hlt, if_neg h, ENNReal.ofReal_mul hs.le, neg_mul]
  simp_rw [hval]
  rw [lintegral_const_mul _ (by
    simp_rw [← ht]
    unfold finiteDiscount
    exact measurable_const.ite (measurableSet_eq_fun (hmτ n) measurable_const)
      ((measurable_const.mul (hmτ n).ennreal_toReal).exp.ennreal_ofReal))]
  rw [(first_passage L hL q hq).2 0 (a n) ha, ← ENNReal.ofReal_mul hs.le]
  simp only [sub_zero, a]
  exact le_rfl
