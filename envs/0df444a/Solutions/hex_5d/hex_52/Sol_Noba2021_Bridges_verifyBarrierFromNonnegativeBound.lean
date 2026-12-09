-- Prove2me | solution 1 for Noba2021.Bridges.verifyBarrierFromNonnegativeBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:00:50.491379+00:00
-- url     : https://prove2.me/submissions/f2f68f2e-d2cd-470a-a3c4-26519501348e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_92.hex_e3.Thm_Noba2021_Bridges_extendVerificationToNegativeReserve
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a β : ℝ) (ha : Eligible M a)
    (hf : ∀ x, Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧
      injectionNPV P q (barrier M a x) < ⊤)
    (hpos : ∀ x ≥ 0, optimalValue M q β x ≤ (v M q β a x : EReal))
    (hneg : ∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) :
    Eligible M a ∧ ∀ x : ℝ,
      Admissible M q x (barrier M a x) ∧
      value P q β (barrier M a x) = (v M q β a x : EReal) ∧
      optimalValue M q β x = value P q β (barrier M a x) := by
  have H := Noba2021.Bridges.extendVerificationToNegativeReserve M q β (v M q β a) hpos hneg
  refine ⟨ha,fun x => ?_⟩
  let π := barrier M a x
  have hp := hf x
  have he : value P q β π = (v M q β a x : EReal) := by
    change (dividendNPV P q π : EReal)-(β:EReal)*(injectionNPV P q π:EReal) = _
    rw [← EReal.coe_ennreal_toReal hp.2.1.ne,← EReal.coe_ennreal_toReal hp.2.2.ne,
      ← EReal.coe_mul,← EReal.coe_sub]
    rfl
  have hl : value P q β π ≤ optimalValue M q β x := by
    unfold optimalValue
    exact le_iSup_of_le ⟨π,hp.1⟩ le_rfl
  exact ⟨hp.1,he,le_antisymm (he ▸ H x) hl⟩
