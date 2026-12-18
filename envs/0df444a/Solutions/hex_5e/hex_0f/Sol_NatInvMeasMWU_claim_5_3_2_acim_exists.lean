-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_acim_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:49.062279+00:00
-- url     : https://prove2.me/submissions/918d3bcb-a680-46fb-976a-fb1db4a9596a

import Theorems.hex_3e.hex_93.Thm_NatInvMeasMWU_acip_of_unif_abs_cont
import Theorems.hex_1b.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_unif_abs_cont

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace AcimAux
open NatInvMeasMWU

theorem fMWI_continuous (a b : ℝ) : Continuous (fMWI a b) := by
  have hc : ContinuousOn (fMW a b) unitInterval := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    have hD : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := by
      rcases eq_or_lt_of_le h0 with h | h
      · subst h; simpa using (Real.exp_pos (a * (0 - b))).ne'
      · have : 0 ≤ (1 - x) * Real.exp (a * (x - b)) := mul_nonneg (by linarith) hE.le
        linarith
    unfold fMW
    exact (continuousAt_id.div (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const))))) hD).continuousWithinAt
  exact hc.mapsToRestrict (fMW_mapsTo a b)

end AcimAux

open NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∃ μ : Measure unitInterval, IsACIP (fMWI a b) μ := by
  obtain ⟨X, hX0, hU⟩ := claim_5_3_2_unif_abs_cont a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  obtain ⟨μ, h1, h2, h3⟩ := acip_of_unif_abs_cont (volume : Measure unitInterval) (fMWI a b)
    (AcimAux.fMWI_continuous a b) X hX0 hU
  exact ⟨μ, h1, h2, h3⟩
