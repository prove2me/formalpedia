-- Prove2me | solution 1 for Mata2024.Bridges.upperAndKillOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:39:22.138374+00:00
-- url     : https://prove2.me/submissions/de657ed5-1dee-4b8f-babe-1e4e9ec1351b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x y : ℝ) (hxy : x ≤ y) (ω : Ω) :
    (∀ t, upper M b x t ω ≤ upper M b y t ω) ∧
    strictBelow (upper M b x) 0 ω ≤ strictBelow (upper M b y) 0 ω ∧
    weakBelow (upper M b x) 0 ω ≤ weakBelow (upper M b y) 0 ω := by
  have h : ∀ t, upper M b x t ω ≤ upper M b y t ω := by
    intro t
    unfold upper Kyprianou.Ch03.reflectedSup
    have : b - y ≤ b - x := by linarith
    have := max_le_max_right (LevyExtrema.SBA.runSup (fun s => M.X s ω) t) this
    linarith
  refine ⟨h, ?_, ?_⟩
  · apply sInf_le_sInf
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, lt_of_le_of_lt (h s) hs, rfl⟩
  · apply sInf_le_sInf
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, le_trans (h s) hs, rfl⟩
