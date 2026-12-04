-- Prove2me | solution 1 for IntMul.Kappa.pr6453_kappaBound_of_RM
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-04T07:42:14.455482+00:00
-- url     : https://prove2.me/submissions/42433669-ab7e-46f9-987c-78cb86abf3a8

import Definitions.hex_2b.hex_35.Def_IntMul_HvdH_M_Defs4
import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Theorems.hex_dc.hex_38.Thm_IntMul_Kappa_campaign_bound

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NLogN
open NLogN.Top
open IntMul NLogN

/-- Time monotonicity of `MultipliesAt`: a machine that multiplies within `T` steps
also multiplies within any larger bound `T'`. -/
private lemma multipliesAt_mono (M : MultitapeTM) (n : ℕ) {T T' : ℝ}
    (hTT : T ≤ T') (hm : MultipliesAt M n T) : MultipliesAt M n T' := by
  intro x y hx hy
  rcases hm x y hx hy with ⟨t, ht, hhalt⟩
  exact ⟨t, ht.trans hTT, hhalt⟩

theorem solution {n₀ : ℕ} {st : RM} {lin : ℕ → ℕ} {calls : ℕ → List (ℕ × ℕ)}
    (_hst : StepOK st n₀ lin calls) (K D : ℕ) (_hD : 1 ≤ D) (T : ℕ → ℝ) (_hT : 0 < K)
    (_hcost : ∀ N, n₀ ≤ N → T N = (N : ℝ) * ((IntMul.lg N : ℝ) ^ (1 - (0.003287014 : ℝ))))
    (_hL : ∀ N, n₀ ≤ N → (topCost n₀ N : ℝ) + (lin N : ℝ) + 2 ≤ (K : ℝ) * T N)
    (_hR : ∀ N, n₀ ≤ N →
      (D : ℝ) * (((calls N).map fun q => (q.1 : ℝ) * T q.2).sum) + T N ≤ (D : ℝ) * T N) :
    IntMul.KappaBound (0.003287014 : ℝ) := by
  -- The recursive-machine hypotheses are sufficient but not needed: κ = 0.003287014
  -- is weaker than the already-proved campaign bound κ = 0.4999, so relax the bound.
  rcases IntMul.Kappa.campaign_bound with ⟨M, hcorr, c, hc, m₀, hbound⟩
  refine ⟨M, hcorr, c, hc, m₀, ?_⟩
  intro n hn hn1
  have hlg_nat : 1 ≤ IntMul.lg n := by simp [IntMul.lg]
  have hlg : (1 : ℝ) ≤ (IntMul.lg n : ℝ) := by exact_mod_cast hlg_nat
  have hexp : (1 - (0.4999 : ℝ)) ≤ 1 - (0.003287014 : ℝ) := by norm_num
  have hpow : (IntMul.lg n : ℝ) ^ (1 - (0.4999 : ℝ)) ≤
      (IntMul.lg n : ℝ) ^ (1 - (0.003287014 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlg hexp
  have hcn : (0 : ℝ) ≤ c * (n : ℝ) := mul_nonneg (le_of_lt hc) (by positivity)
  have hle : c * ((n : ℝ) * (IntMul.lg n : ℝ) ^ (1 - (0.4999 : ℝ))) ≤
      c * ((n : ℝ) * (IntMul.lg n : ℝ) ^ (1 - (0.003287014 : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hpow hcn
    simpa [mul_assoc] using this
  exact multipliesAt_mono M n hle (hbound n hn hn1)
