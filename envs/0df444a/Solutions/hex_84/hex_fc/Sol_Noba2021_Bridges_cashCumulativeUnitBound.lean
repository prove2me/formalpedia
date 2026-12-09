-- Prove2me | solution 1 for Noba2021.Bridges.cashCumulativeUnitBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:28.082103+00:00
-- url     : https://prove2.me/submissions/f25ec87f-307d-4503-b32f-06ef3ab3c0b7

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q) :
    discountedIntegral q A ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-q*(n:ℝ))) * ENNReal.ofReal (A ((n:ℝ≥0)+1)) := by
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hn := (Noba2021.Bridges.atomStieltjesBridge B hB0).2
  have hlim : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hB0 t ht).symm))
  let I (n : ℕ) := Icc (n:ℝ) ((n:ℝ)+1)
  have hc : (⋃ n, I n) = Ici (0:ℝ) := by
    ext t
    simp only [mem_iUnion,mem_Ici]
    constructor
    · rintro ⟨n,hn⟩
      exact (Nat.cast_nonneg n).trans hn.1
    · intro ht
      exact ⟨⌊t⌋₊,Nat.floor_le ht,(Nat.lt_floor_add_one t).le⟩
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  unfold Noba2021.discountedIntegral AvramDividend.BailOut.discountedIntegral
  change (∫⁻ t, f t ∂(pathMeasure A)) ≤ _
  rw [← hμ]
  change (∫⁻ t, f t ∂B.measure) ≤ _
  rw [← lintegral_add_compl f measurableSet_Ici,compl_Ici,Measure.restrict_eq_zero.mpr hn,
    lintegral_zero_measure,add_zero,← hc]
  apply (lintegral_iUnion_le I f).trans
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    _ ≤ ∫⁻ _ in I n, ENNReal.ofReal (Real.exp (-q*(n:ℝ))) ∂B.measure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hq)))
    _ ≤ (ENNReal.ofReal (Real.exp (-q*(n:ℝ)))) * B.measure (Iic ((n:ℝ)+1)) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact fun _ ht => ht.2
    _ = _ := by
      rw [B.measure_Iic hlim,sub_zero]
      exact congrArg (fun z : ℝ => ENNReal.ofReal (Real.exp (-q*(n:ℝ))) * ENNReal.ofReal z)
        (by simpa only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using hBA ((n:ℝ≥0)+1))
