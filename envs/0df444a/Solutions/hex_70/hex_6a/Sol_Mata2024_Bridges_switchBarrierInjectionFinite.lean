-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierInjectionFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:05.368534+00:00
-- url     : https://prove2.me/submissions/f2db750e-fb79-4b21-88b1-22238cd080b7

import Theorems.hex_ff.hex_a6.Thm_Mata2024_Bridges_switchBarrierInjectionEnvelope
import Theorems.hex_69.hex_2b.Thm_Mata2024_Bridges_switchRegulatorFiniteFromEnvelope
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b) (π : Policy Ω)
    (hπ : IsSwitchBarrier S i b x π) : switchNPV S i π.R < ⊤ := by
  obtain ⟨a,c,ha,hk,hDisc⟩ := Mata2024.Bridges.switchDiscountBound S hS.1
  obtain ⟨B,hF,hPath⟩ := Mata2024.Bridges.switchBarrierInjectionEnvelope S hS i x b hb π hπ a ha
  have hR : ∀ᵐ ω ∂S.Pmap i, Monotone (fun u => π.R u ω) ∧ 0 ≤ π.R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun u => π.R u ω) (Ici t) t :=
    hπ.1.2.2.mono (fun _ hw => ⟨hw.2.1,hw.2.2.2.1,hw.2.2.2.2.2⟩)
  exact Mata2024.Bridges.switchRegulatorFiniteFromEnvelope S i π.R hR a c ha hk (hDisc i) B hF hPath
