-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstHoldLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:31:03.071145+00:00
-- url     : https://prove2.me/submissions/a9b6306e-4329-4a67-9677-9fedc4c2e86c

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    (∀ t : ℝ≥0, S.Pmap i {ω | S.state 1 ω = j ∧ t < S.hold 0 ω} =
      ENNReal.ofReal (S.rate i j / exitRate S i * Real.exp (-exitRate S i*(t:ℝ)))) ∧
    S.Pmap i {ω | S.state 1 ω = j} = ENNReal.ofReal (S.rate i j / exitRate S i) := by
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.2.2.1 i).2.1
  have hPath := hS.2.2.2.2.2.2.1 i
  have H (t : ℝ≥0) : S.Pmap i {ω | S.state 1 ω = j ∧ t < S.hold 0 ω} =
      ENNReal.ofReal (S.rate i j / exitRate S i * Real.exp (-exitRate S i*(t:ℝ))) := by
    have Hlaw := hS.2.2.2.2.2.2.2.1 i 0 i j hij t univ MeasurableSet.univ
    have H1 : S.Pmap i {ω | chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i} = 1 := by
      rw [← measure_univ (μ := S.Pmap i)]
      apply measure_congr
      filter_upwards [hPath] with ω ho
      apply propext
      change (chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i) ↔ ω ∈ univ
      simp [ho.1]
    have H2 : S.Pmap i {ω | chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i ∧
        S.state (0+1) ω = j ∧ t < S.hold 0 ω} =
        S.Pmap i {ω | S.state 1 ω = j ∧ t < S.hold 0 ω} := by
      apply measure_congr
      filter_upwards [hPath] with ω ho
      apply propext
      change (chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i ∧ S.state 1 ω = j ∧ t < S.hold 0 ω)
        ↔ (S.state 1 ω = j ∧ t < S.hold 0 ω)
      simp [ho.1]
    exact H2.symm.trans (by simpa only [H1,one_mul] using Hlaw)
  refine ⟨H,?_⟩
  have he : S.Pmap i {ω | S.state 1 ω = j} =
      S.Pmap i {ω | S.state 1 ω = j ∧ 0 < S.hold 0 ω} := by
    apply measure_congr
    filter_upwards [hPath] with ω ho
    apply propext
    change (S.state 1 ω = j) ↔ (S.state 1 ω = j ∧ 0 < S.hold 0 ω)
    simp [(ho.2.1 0).1]
  rw [he,H 0]
  simp
