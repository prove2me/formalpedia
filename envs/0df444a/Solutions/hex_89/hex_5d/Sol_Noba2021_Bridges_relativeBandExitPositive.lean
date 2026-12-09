-- Prove2me | solution 1 for Noba2021.Bridges.relativeBandExitPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:35:59.964138+00:00
-- url     : https://prove2.me/submissions/09072da9-47f6-4a1c-81c4-a7194f9d31d1

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, 0 < min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω) := by
  let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
  have H := (Noba2021.Bridges.relativeBandExitClock M δ hδ).2
  filter_upwards [H] with ω ho
  change 0<τ ω
  by_contra! h
  have H₀ : τ ω=(0:ℝ≥0) := le_antisymm h bot_le
  have H₁ := ho.2 0 H₀
  simpa only [M.levy.start_zero,abs_zero,hδ.not_ge] using H₁
