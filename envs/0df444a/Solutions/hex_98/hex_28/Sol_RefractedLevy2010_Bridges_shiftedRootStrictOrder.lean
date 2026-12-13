-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedRootStrictOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:14:57.785093+00:00
-- url     : https://prove2.me/submissions/f37449ef-60a2-4204-ae8c-47344cebc103

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution (ψ : ℝ → ℝ) (δ q p r : ℝ) (hδ : 0 < δ) (hq : 0 < q)
    (hzero : ψ 0 = 0)
    (hcont : ContinuousOn (fun θ => ψ θ - δ*θ) (Ici (0 : ℝ)))
    (htop : Tendsto (fun θ => ψ θ - δ*θ) atTop atTop)
    (hp : IsRoot ψ q p) (hr : IsRoot (fun θ => ψ θ - δ*θ) q r) :
    0 < p ∧ p < r := by
  have hpm : 0 ≤ p ∧ ψ p = q := hp.1
  have hp' : 0 < p := by
    rcases hpm.1.eq_or_lt with h | h
    · have hh := hpm.2
      rw [← h, hzero] at hh
      linarith
    · exact h
  have hqlo : ψ p - δ*p < q := by
    rw [hpm.2]
    linarith [mul_pos hδ hp']
  obtain ⟨a,ha,hqa⟩ : ∃ a : ℝ, p ≤ a ∧ q ≤ ψ a - δ*a := by
    have he : ∀ᶠ a : ℝ in atTop, p ≤ a ∧ q ≤ ψ a - δ*a :=
      (eventually_ge_atTop p).and (htop.eventually (eventually_ge_atTop q))
    exact he.exists
  have hc : ContinuousOn (fun θ => ψ θ - δ*θ) (Icc p a) :=
    hcont.mono fun x hx => hpm.1.trans hx.1
  obtain ⟨z,hz,hzq⟩ := intermediate_value_Icc ha hc
    (show q ∈ Icc (ψ p - δ*p) (ψ a - δ*a) from ⟨hqlo.le,hqa⟩)
  have hpz : p < z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [← h] at hzq
      exact (hqlo.ne hzq).elim
    · exact h
  exact ⟨hp',hpz.trans_le (hr.2 ⟨hpm.1.trans hz.1,hzq⟩)⟩
