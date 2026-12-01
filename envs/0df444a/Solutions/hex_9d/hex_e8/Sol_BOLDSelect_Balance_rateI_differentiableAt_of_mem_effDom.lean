-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_differentiableAt_of_mem_effDom
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:30:38.253157+00:00
-- url     : https://prove2.me/submissions/af648b50-2d36-4e93-8b82-b970ebba4dcf

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_8a.hex_ae.Thm_BOLDSelect_Balance_rateI_differentiableAt

open MeasureTheory Filter Topology
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M)
    (u θ : ℝ) (hP : IsProbabilityMeasure (Fam x θ)) (h : (u, θ) ∈ effDom Fam x) :
    DifferentiableAt ℝ (fun v => (rateI Fam x v θ).toReal) u := by
  apply rateI_differentiableAt Fam x u θ hP
  have hopen : IsOpen (effDom Fam x) := isOpen_interior
  have hc : Continuous (fun v : ℝ => (v, θ)) := by fun_prop
  have := (hopen.preimage hc).mem_nhds (show u ∈ (fun v : ℝ => (v, θ)) ⁻¹' effDom Fam x from h)
  filter_upwards [this] with v hv
  exact interior_subset hv
