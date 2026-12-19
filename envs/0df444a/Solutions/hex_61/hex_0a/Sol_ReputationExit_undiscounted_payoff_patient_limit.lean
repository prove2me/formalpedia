-- Prove2me | solution 1 for ReputationExit.undiscounted_payoff_patient_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:32.210374+00:00
-- url     : https://prove2.me/submissions/912a5297-d5e7-4cc3-a49f-343db34f26a3

import Mathlib.Analysis.Complex.AbelLimit

set_option autoImplicit false



namespace ReputationExit.PLMAux

open Filter Topology Finset

theorem main (f v : ℕ → ℝ) (V : ℝ)
    (hconv : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n, v t * ∏ s ∈ Finset.range (t + 1), f s)
      atTop (𝓝 V)) :
    Tendsto (fun δ : ℝ => ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (𝓝[<] 1) (𝓝 V) := by
  have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hconv
  refine h.congr (fun δ => ?_)
  exact tsum_congr (fun t => by ring)

end ReputationExit.PLMAux


open Filter Topology in
theorem solution (f v : ℕ → ℝ) (V : ℝ)
    (hconv : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range n, v t * ∏ s ∈ Finset.range (t + 1), f s)
      atTop (𝓝 V)) :
    Tendsto (fun δ : ℝ => ∑' t : ℕ, δ ^ t * v t * ∏ s ∈ Finset.range (t + 1), f s)
      (𝓝[<] 1) (𝓝 V) :=
  ReputationExit.PLMAux.main f v V hconv
