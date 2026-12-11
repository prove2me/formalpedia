-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstLegObservation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:01:17.945369+00:00
-- url     : https://prove2.me/submissions/8e977d09-56e4-4d3e-97b0-dad25d4618e0

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, t < S.hold 0 ω →
      (S.X t ω,S.H t ω) = (S.driver (0,i) ω t,i) := by
  filter_upwards [hS.2.2.2.2.2.2.1 i,
    Mata2024.Bridges.switchEpochBracket S hS i] with ω ho hE
  intro t ht
  have he : epoch S 1 ω = S.hold 0 ω := by simp [epoch]
  have hid : segmentIndex S t ω = 0 :=
    (hE.2.2.2.2 t 0).mpr ⟨by simp [epoch],he ▸ ht⟩
  rw [(ho.2.2.2 t).1,(ho.2.2.2 t).2,hid,ho.1]
  unfold concatenated
  simp [hid,ho.1,epoch]
