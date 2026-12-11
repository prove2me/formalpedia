-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierNegativeAffine
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:04.439892+00:00
-- url     : https://prove2.me/submissions/455d5c2c-efbf-4916-8485-9827927906a9

import Theorems.hex_cd.hex_70.Thm_Mata2024_Bridges_switchBarrierShiftBelow
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) (x : ℝ) (hx : x ≤ 0) :
    Vb S β b x i = β*x+Vb S β b 0 i := by
  let π := switchBarrier S i b 0
  let δ := 0-x
  let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω+δ⟩
  let π' := switchBarrier S i b x
  have H := Mata2024.map_reflection S hS β hβ b hb 0 i
  have H' := Mata2024.map_reflection S hS β hβ b hb x i
  obtain ⟨hρ,hRρ⟩ := Mata2024.Bridges.switchBarrierShiftBelow S hS.1 i b hb x 0 le_rfl hx π H.1
  have hEq := H'.2.2.2 ρ hρ
  have hL : switchNPV S i π'.L = switchNPV S i π.L := by
    unfold switchNPV
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω ho
    have H : (fun t => π'.L t ω) = (fun t => π.L t ω) :=
      funext (fun t => (ho t).1.symm)
    rw [H]
  have hR : switchNPV S i π'.R = switchNPV S i ρ.R := by
    unfold switchNPV
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω ho
    have H : (fun t => π'.R t ω) = (fun t => ρ.R t ω) :=
      funext (fun t => (ho t).2.symm)
    rw [H]
  let L := switchNPV S i π.L
  let R := switchNPV S i π.R
  have hLf : L < ⊤ := H.2.2.1
  have hRf : R < ⊤ := H.2.1.2.2
  have hδ : 0 ≤ δ := sub_nonneg.mpr hx
  have hR' : switchNPV S i π'.R = R+ENNReal.ofReal δ := hR.trans hRρ
  have hd : ((ENNReal.ofReal δ : ℝ≥0∞):EReal) = (δ:EReal) := by
    rw [←EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ]
  have hLx : Vb S β b x i = L.toReal-β*(R.toReal+δ) := by
    change ((switchNPV S i π'.L : EReal) - (β : EReal)*(switchNPV S i π'.R:EReal)).toReal = _
    rw [hR',hL,EReal.coe_ennreal_add,hd,← EReal.coe_ennreal_toReal hLf.ne,← EReal.coe_ennreal_toReal hRf.ne,
      ← EReal.coe_add,← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  have hL0 : Vb S β b 0 i = L.toReal-β*R.toReal := by
    change ((L : EReal) - (β:EReal)*(R:EReal)).toReal = _
    rw [← EReal.coe_ennreal_toReal hLf.ne,← EReal.coe_ennreal_toReal hRf.ne,
      ← EReal.coe_mul,← EReal.coe_sub,EReal.toReal_coe]
  rw [hLx,hL0]
  dsimp [δ]
  ring
