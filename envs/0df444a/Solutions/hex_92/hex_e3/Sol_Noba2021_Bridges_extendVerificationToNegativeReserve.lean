-- Prove2me | solution 1 for Noba2021.Bridges.extendVerificationToNegativeReserve
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:56:23.649439+00:00
-- url     : https://prove2.me/submissions/67d7408e-3965-4076-9a1d-8553560b6e9c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7d.hex_30.Thm_Noba2021_Bridges_negativeReservePolicyShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q β : ℝ) (w : ℝ → ℝ)
    (hpos : ∀ x ≥ 0, optimalValue M q β x ≤ (w x : EReal))
    (hneg : ∀ x ≤ 0, w x = w 0 + β*x) :
    ∀ x : ℝ, optimalValue M q β x ≤ (w x : EReal) := by
  intro x
  by_cases hx : 0 ≤ x
  · exact hpos x hx
  · have hx' := le_of_not_ge hx
    unfold optimalValue
    apply iSup_le
    intro ⟨π,hπ⟩
    obtain ⟨ρ,hρ,hL,hR⟩ := Noba2021.Bridges.negativeReservePolicyShift M q x hx' π hπ
    have hc : (injectionNPV P q ρ).toReal - x = (injectionNPV P q π).toReal := by
      rw [hR,ENNReal.toReal_add hρ.2.2.ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hx'),sub_eq_add_neg]
    have hV : value P q β π = value P q β ρ + ((β*x : ℝ):EReal) := by
      change (dividendNPV P q π : EReal) - (β:EReal)*(injectionNPV P q π:EReal) =
        (dividendNPV P q ρ : EReal) - (β:EReal)*(injectionNPV P q ρ:EReal) + _
      rw [hL,← EReal.coe_ennreal_toReal hπ.2.2.ne,← EReal.coe_ennreal_toReal hρ.2.2.ne,← hc,
        ← EReal.coe_mul,← EReal.coe_mul]
      generalize hD : ((dividendNPV P q ρ : ℝ≥0∞):EReal) = D
      cases D with
      | bot => simp
      | top => simp only [← EReal.coe_sub, EReal.top_sub_coe, EReal.top_add_coe]
      | coe d =>
        rw [← EReal.coe_sub,← EReal.coe_sub,← EReal.coe_add]
        congr 1
        ring
    have hbound : value P q β ρ ≤ (w 0 : EReal) := by
      exact (le_iSup (fun η : {p : Policy Ω // Admissible M q 0 p} => value P q β η.1)
        ⟨ρ,hρ⟩).trans (hpos 0 le_rfl)
    rw [hV,hneg x hx',EReal.coe_add]
    exact add_le_add hbound le_rfl
