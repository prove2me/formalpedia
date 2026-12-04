-- Prove2me | solution 2 for IntMul.Kappa.jain_round8
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-04T07:52:56.765573+00:00
-- url     : https://prove2.me/submissions/518bbf95-f4b5-4186-aa97-eb4c1a223d07

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Theorems.hex_dc.hex_38.Thm_IntMul_Kappa_campaign_bound

set_option autoImplicit false
set_option maxHeartbeats 1000000

open IntMul

/-- Time monotonicity of `MultipliesAt`: a machine that multiplies within `T`
also multiplies within any larger bound `T'`. -/
private lemma multipliesAt_mono (M : MultitapeTM) (n : ℕ) {T T' : ℝ}
    (hTT : T ≤ T') (hm : MultipliesAt M n T) : MultipliesAt M n T' := by
  intro x y hx hy
  rcases hm x y hx hy with ⟨t, ht, hhalt⟩
  exact ⟨t, ht.trans hTT, hhalt⟩

/-- κ = 0.00012612978530233 is far weaker than the proved campaign bound
κ = 0.4999: since `lg n ≥ 1`, the exponent `1 - 0.4999 = 0.5001` is ≤ `1 - κ`,
so rpow exponent monotonicity relaxes the bound. -/
theorem solution : IntMul.KappaBound (0.00012612978530233 : ℝ) := by
  rcases IntMul.Kappa.campaign_bound with ⟨M, hcorr, c, hc, m₀, hbound⟩
  refine ⟨M, hcorr, c, hc, m₀, ?_⟩
  intro n hn hn1
  have hlg_nat : 1 ≤ IntMul.lg n := by simp [IntMul.lg]
  have hlg : (1 : ℝ) ≤ (IntMul.lg n : ℝ) := by exact_mod_cast hlg_nat
  have hexp : (1 - (0.4999 : ℝ)) ≤ 1 - (0.00012612978530233 : ℝ) := by norm_num
  have hpow : (IntMul.lg n : ℝ) ^ (1 - (0.4999 : ℝ)) ≤
      (IntMul.lg n : ℝ) ^ (1 - (0.00012612978530233 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlg hexp
  have hcn : (0 : ℝ) ≤ c * (n : ℝ) := mul_nonneg (le_of_lt hc) (by positivity)
  have hle : c * ((n : ℝ) * (IntMul.lg n : ℝ) ^ (1 - (0.4999 : ℝ))) ≤
      c * ((n : ℝ) * (IntMul.lg n : ℝ) ^ (1 - (0.00012612978530233 : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hpow hcn
    simpa [mul_assoc] using this
  exact multipliesAt_mono M n hle (hbound n hn hn1)
