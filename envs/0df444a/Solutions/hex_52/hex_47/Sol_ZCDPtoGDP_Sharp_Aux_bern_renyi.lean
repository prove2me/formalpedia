-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.bern_renyi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:26:17.102743+00:00
-- url     : https://prove2.me/submissions/551235e3-5ccc-4b36-89ca-a809cc31bdb3

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_BERN1
open ZCDPtoGDP.Sharp

lemma rn_atom (P Q : Measure Bool) [IsFiniteMeasure P] [IsFiniteMeasure Q] (b : Bool) :
    P.rnDeriv (P + Q) b * (P + Q) {b} = P {b} := by
  have h := Measure.setLIntegral_rnDeriv (μ := P) (ν := P + Q)
    (Measure.AbsolutelyContinuous.rfl.add_right Q) {b}
  rw [lintegral_singleton] at h
  exact h

lemma term_eq (r s n a c : ℝ≥0∞) (η : ℝ) (hη : 1 < η) (hn : n = a + c) (hnt : n ≠ ⊤)
    (hr : r * n = a) (hs : s * n = c) :
    r ^ η * s ^ (1 - η) * n = a ^ η * c ^ (1 - η) := by
  by_cases h0 : n = 0
  · have ha : a = 0 := by
      have : a ≤ n := by rw [hn]; exact le_self_add
      rw [h0] at this; exact le_antisymm this bot_le
    have hc : c = 0 := by
      have : c ≤ n := by rw [hn]; exact le_add_self
      rw [h0] at this; exact le_antisymm this bot_le
    rw [h0, ha, hc, ENNReal.zero_rpow_of_pos (by linarith), zero_mul, mul_zero]
  · have hst : s ≠ ⊤ := by
      intro h; rw [h, ENNReal.top_mul h0] at hs
      exact hnt (by rw [hn, ← hs]; simp)
    rw [← hr, ← hs, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0:ℝ) ≤ η),
      ENNReal.mul_rpow_of_ne_top hst hnt]
    have : n ^ η * n ^ (1 - η) = n := by
      rw [← ENNReal.rpow_add _ _ h0 hnt]; simp
    calc r ^ η * s ^ (1 - η) * n = r ^ η * s ^ (1 - η) * (n ^ η * n ^ (1 - η)) := by rw [this]
      _ = _ := by ring

lemma integral_bool (P Q : Measure Bool) [IsFiniteMeasure P] [IsFiniteMeasure Q] (η : ℝ)
    (hη : 1 < η) :
    ∫⁻ ω, (P.rnDeriv (P + Q) ω) ^ η * (Q.rnDeriv (P + Q) ω) ^ (1 - η) ∂(P + Q) =
      P {true} ^ η * Q {true} ^ (1 - η) + P {false} ^ η * Q {false} ^ (1 - η) := by
  rw [lintegral_fintype, Fintype.sum_bool]
  have key : ∀ b : Bool, (P.rnDeriv (P + Q) b) ^ η * (Q.rnDeriv (P + Q) b) ^ (1 - η) *
      (P + Q) {b} = P {b} ^ η * Q {b} ^ (1 - η) := fun b =>
    term_eq _ _ _ _ _ η hη (Measure.add_apply _ _ _) (measure_ne_top _ _)
      (rn_atom P Q b) (by rw [add_comm P Q]; exact rn_atom Q P b)
  rw [key, key]

lemma bern_true (p : ℝ) : bern p {true} = ENNReal.ofReal p := by
  simp [bern]

lemma bern_false (p : ℝ) : bern p {false} = ENNReal.ofReal (1 - p) := by
  simp [bern]

lemma bern_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (bern p) := by
  constructor
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]; simp

instance (p : ℝ) : IsFiniteMeasure (bern p) := by
  constructor
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end ZG_BERN1

open ZCDPtoGDP.Sharp in
theorem solution (p q η : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hη : 1 < η) :
    IsProbabilityMeasure (bern p) ∧
    renyiDiv η (bern p) (bern q) = (((η - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal p ^ η * ENNReal.ofReal q ^ (1 - η) +
        ENNReal.ofReal (1 - p) ^ η * ENNReal.ofReal (1 - q) ^ (1 - η)) := by
  refine ⟨ZG_BERN1.bern_prob p hp0 hp1, ?_⟩
  unfold renyiDiv
  rw [ZG_BERN1.integral_bool _ _ η hη, ZG_BERN1.bern_true, ZG_BERN1.bern_true,
    ZG_BERN1.bern_false, ZG_BERN1.bern_false]
