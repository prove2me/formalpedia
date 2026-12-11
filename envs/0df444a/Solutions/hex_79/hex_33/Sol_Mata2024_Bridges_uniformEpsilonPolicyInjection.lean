-- Prove2me | solution 1 for Mata2024.Bridges.uniformEpsilonPolicyInjection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:40:56.333874+00:00
-- url     : https://prove2.me/submissions/6ac6da67-d2b8-49e1-84b1-489747c041dd

import Theorems.hex_86.hex_ad.Thm_Mata2024_Bridges_switchCashUpperBoundWithEnvelope
import Theorems.hex_f9.hex_25.Thm_Mata2024_Bridges_switchOptimalValueSlopes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 0, ∀ π : Policy Ω, switchAdmissible S i x π →
      ((V S β x i-ε:ℝ):EReal) ≤ switchValue S β i π →
      switchNPV S i π.R ≤ ENNReal.ofReal C := by
  obtain ⟨B,hB,hCB⟩ := Mata2024.Bridges.switchCashUpperBoundWithEnvelope S hS i
  let C := max 0 ((B.toReal-V S β 0 i+ε)/(β-1))
  refine ⟨C,le_max_left _ _,?_⟩
  intro x hx π hπ he
  let L := switchNPV S i π.L
  let R := switchNPV S i π.R
  have hr : R < ⊤ := hπ.2.2
  have ht : ENNReal.ofReal x+B+R < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hB⟩,hr⟩
  have upper : L ≤ ENNReal.ofReal x+B+R := hCB x hx π hπ
  have hl := upper.trans_lt ht
  have hu := ENNReal.toReal_mono ht.ne upper
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hB.ne⟩) hr.ne,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hB.ne,ENNReal.toReal_ofReal hx] at hu
  change _ ≤ (L:EReal)-(β:EReal)*(R:EReal) at he
  rw [← EReal.coe_ennreal_toReal hl.ne,← EReal.coe_ennreal_toReal hr.ne,
    ← EReal.coe_mul,← EReal.coe_sub,EReal.coe_le_coe_iff] at he
  have H := (Mata2024.Bridges.switchOptimalValueSlopes S hS β hβ i 0 x le_rfl hx).1
  have hC : R.toReal ≤ C := by
    refine le_trans ((le_div_iff₀ (sub_pos.mpr hβ)).mpr ?_) (le_max_right _ _)
    linarith
  change R ≤ ENNReal.ofReal C
  rw [← ENNReal.ofReal_toReal hr.ne]
  exact ENNReal.ofReal_le_ofReal hC
