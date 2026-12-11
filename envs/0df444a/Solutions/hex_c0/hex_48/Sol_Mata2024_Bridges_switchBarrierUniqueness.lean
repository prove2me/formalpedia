-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:51.973652+00:00
-- url     : https://prove2.me/submissions/9e397041-f0dc-40a3-be03-b36f35269412

import Theorems.hex_b2.hex_a6.Thm_Mata2024_Bridges_variableUpperPolicyPathBundle
import Theorems.hex_6d.hex_50.Thm_Mata2024_Bridges_variableUpperStieltjesPairUnique
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) (b : E → ℝ) (hb : ∀ j, 0 ≤ b j)
    (x : ℝ) (π ρ : Policy Ω) (hπ : IsSwitchBarrier S i b x π) (hρ : IsSwitchBarrier S i b x ρ) :
    ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, π.L t ω = ρ.L t ω ∧ π.R t ω = ρ.R t ω := by
  filter_upwards [hπ.1.2.2,hρ.1.2.2,hπ.2,hρ.2] with ω p q rp rq
  let Y : ℝ≥0 → ℝ := fun t => x + S.X t ω
  let a : ℝ≥0 → ℝ := fun t => b (S.H t ω)
  obtain ⟨U,L,hU0,hL0,hUL,hb₁,hUs,hLs,hm⟩ :=
    Mata2024.Bridges.variableUpperPolicyPathBundle Y _ _ a (fun t => hb (S.H t ω))
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      rp.1 rp.2.1 rp.2.2.1 rp.2.2.2
  obtain ⟨U',L',hU0',hL0',hUL',hb₂,hUs',hLs',hm'⟩ :=
    Mata2024.Bridges.variableUpperPolicyPathBundle Y _ _ a (fun t => hb (S.H t ω))
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
      rq.1 rq.2.1 rq.2.2.1 rq.2.2.2
  obtain ⟨hU,hL⟩ := Mata2024.Bridges.variableUpperStieltjesPairUnique
    (fun s => if s < 0 then 0 else Y s.toNNReal) (fun s => a s.toNNReal)
    U L U' L' hU0 hL0 hU0' hL0' hb₁ hb₂ hUs hLs hUs' hLs' hm hm'
  intro t
  exact ⟨(hUL t).1.symm.trans (hU ▸ (hUL' t).1),(hUL t).2.symm.trans (hL ▸ (hUL' t).2)⟩
