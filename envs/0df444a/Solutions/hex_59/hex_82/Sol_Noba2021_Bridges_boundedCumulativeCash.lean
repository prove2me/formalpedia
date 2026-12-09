-- Prove2me | solution 1 for Noba2021.Bridges.boundedCumulativeCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:04.689873+00:00
-- url     : https://prove2.me/submissions/4dd9b43c-9e99-4277-a5f2-8c5e8125036f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (q B : ℝ) (hq : 0 ≤ q) (hb : ∀ t, A t ≤ B) :
    discountedIntegral q A ≤ ENNReal.ofReal B := by
  obtain ⟨U,hU0,hU,hUm⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA hA0 hAr
  have hn := (Noba2021.Bridges.atomStieltjesBridge U hU0).2
  have hlim : Tendsto U atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hU0 t ht).symm))
  let I (n : ℕ) := Iic (n:ℝ)
  have hc : (⋃ n, I n) = univ := by
    ext t
    simp only [mem_iUnion,mem_Iic,mem_univ,iff_true,I]
    exact exists_nat_ge t
  have hI : Monotone I := fun i j h => Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hf : U.measure univ ≤ ENNReal.ofReal B := by
    rw [← hc,hI.measure_iUnion]
    apply iSup_le
    intro n
    change U.measure (Iic (n:ℝ)) ≤ _
    rw [U.measure_Iic hlim,sub_zero]
    apply ENNReal.ofReal_le_ofReal
    have hh := hU (n:ℝ≥0)
    rw [NNReal.coe_natCast] at hh
    rw [hh]
    exact hb (n:ℝ≥0)
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  change (∫⁻ t, f t ∂(pathMeasure A)) ≤ _
  rw [← hUm,← lintegral_add_compl f measurableSet_Ici,compl_Ici,Measure.restrict_eq_zero.mpr hn,
    lintegral_zero_measure,add_zero]
  apply le_trans _ hf
  calc
    _ ≤ ∫⁻ _ in Ici (0:ℝ), (1:ℝ≥0∞) ∂U.measure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hh := ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht))
      simpa [f] using hh
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ,one_mul]
      exact measure_mono (subset_univ _)
