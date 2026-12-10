-- Prove2me | solution 1 for Mata2024.proposition4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:39:39.640206+00:00
-- url     : https://prove2.me/submissions/6c0d9bda-93bc-4f20-9da3-19d75a84bc1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_11.hex_84.Thm_Mata2024_Bridges_switchArbitraryPolicyUpper
import Theorems.hex_ac.hex_fe.Thm_Mata2024_Bridges_switchArbitraryPolicyLowerApprox
import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
    ∀ x ≥ 0, ∀ i : E,
      switchOpt S β x i =
        terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β (V S β) y i) ∧
      V S β x i = Gamma S β (V S β) x i := by
  intro x hx i
  obtain ⟨_,hFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
  have he := (hFin x hx).1
  have hUpper := Mata2024.Bridges.switchArbitraryPolicyUpper S hS β hβ i x hx
  have hLower : terminalOpt (S.single i) (S.q i) (exitRate S i) β x
      (fun y => hat S β (V S β) y i) ≤ switchOpt S β x i := by
    unfold terminalOpt
    apply iSup_le
    intro ρ
    apply EReal.le_of_forall_lt_iff_le.mp
    intro z hz
    rw [he,EReal.coe_lt_coe_iff] at hz
    have H := Mata2024.Bridges.switchArbitraryPolicyLowerApprox S hS β hβ i x hx
      ρ.1 ρ.2 (z-V S β x i) (sub_pos.mpr hz)
    rw [he,← EReal.coe_add,add_comm (V S β x i),sub_add_cancel] at H
    exact H
  have hE := le_antisymm hUpper hLower
  refine ⟨hE,?_⟩
  unfold Gamma
  rw [← hE,he,EReal.toReal_coe]
