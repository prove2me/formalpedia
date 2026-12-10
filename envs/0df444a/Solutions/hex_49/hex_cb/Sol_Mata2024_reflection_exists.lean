-- Prove2me | solution 1 for Mata2024.reflection_exists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:44:36.890095+00:00
-- url     : https://prove2.me/submissions/b5d19e81-74c1-4efa-b2a0-6e9eceb41c6a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x : ℝ) (hb : Eligible M b) :
  IsBarrier M b x (barrier M b x) ∧
    ∀ π : Policy Ω, IsBarrier M b x π →
      ∀ᵐ ω ∂P, ∀ t, π.L t ω = (barrier M b x).L t ω ∧
        π.R t ω = (barrier M b x).R t ω := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  exact Noba2021.reflection_exists P F N b x hb
