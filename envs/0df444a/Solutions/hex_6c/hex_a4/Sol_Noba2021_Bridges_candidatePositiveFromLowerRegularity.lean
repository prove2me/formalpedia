-- Prove2me | solution 1 for Noba2021.Bridges.candidatePositiveFromLowerRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:08:05.004756+00:00
-- url     : https://prove2.me/submissions/1ae2eb96-3bf6-4269-94ea-14ed3f73363e

import Theorems.hex_29.hex_8e.Thm_Noba2021_Bridges_drawdownDiscountAtZeroFromLowerRegularity
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0<q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1<β)
    (hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) :
    0 < candidate M q β := by
  obtain ⟨hs,_,_,_,_,_,_,_,_⟩ := Noba2021.candidate_properties P F M hM q hq hreg β hβ
  have H := (Noba2021.Bridges.drawdownDiscountAtZeroFromLowerRegularity M q hq hDown).const_mul β
  simp only [mul_one] at H
  have hE := H.eventually (lt_mem_nhds hβ)
  obtain ⟨U,hU,hG⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hE
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hU
  have hLower : δ≤candidate M q β := by
    refine le_csInf hs ?_
    intro x hx
    by_contra! h
    have hu : x∈U := hBall (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1.le]
      exact h)
    exact hx.2.not_gt (hG ⟨hu,hx.1⟩)
  exact hδ.trans_le hLower
