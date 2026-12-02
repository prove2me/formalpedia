-- Prove2me | solution 1 for GMCPBandit.Regret.second_moment_of_subgaussian_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:57:05.141042+00:00
-- url     : https://prove2.me/submissions/c17c9395-67ba-4477-9fd7-25ca81eb9a2a

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (hY : Measurable Y) (V : ℝ) (hV : 0 < V)
    (htail : ∀ τ : ℝ, 0 ≤ τ →
      P {ω | τ ≤ |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-τ ^ 2 / (2 * V)))) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * V) := by
  rw [lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall fun ω => sq_nonneg (Y ω))
    (hY.pow_const 2).aemeasurable]
  have hle : ∀ u ∈ Set.Ioi (0 : ℝ), P {ω | u < Y ω ^ 2} ≤
      ENNReal.ofReal (2 * Real.exp ((-(1 / (2 * V))) * u)) := by
    intro u hu
    have hu0 : 0 < u := hu
    refine (measure_mono fun ω hω => ?_).trans (htail (Real.sqrt u) (Real.sqrt_nonneg u)) |>.trans ?_
    · simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hω.le
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Real.sq_sqrt hu0.le]; congr 2; ring
  calc ∫⁻ u in Set.Ioi 0, P {ω | u < Y ω ^ 2}
      ≤ ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (2 * Real.exp ((-(1 / (2 * V))) * u)) :=
        setLIntegral_mono' measurableSet_Ioi hle
    _ = ENNReal.ofReal (∫ u in Set.Ioi 0, 2 * Real.exp ((-(1 / (2 * V))) * u)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact ((integrableOn_exp_mul_Ioi (by
            have : 0 < 1 / (2 * V) := by positivity
            linarith) 0).const_mul 2)
        · exact Filter.Eventually.of_forall fun u => by positivity
    _ = ENNReal.ofReal (4 * V) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by
            have : 0 < 1 / (2 * V) := by positivity
            linarith) 0]
        congr 1
        simp only [mul_zero, Real.exp_zero]
        field_simp
        ring

