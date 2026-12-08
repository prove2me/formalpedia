-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_zero_ruin_strategy_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:56:04.645432+00:00
-- url     : https://prove2.me/submissions/8df1df68-e738-43a0-89f4-8871680687bf

import Theorems.hex_5b.hex_a2.Thm_LoeffenRenaud2010_Bridges_actual_zero_ruin_initial_liquidation
import Theorems.hex_36.hex_c8.Thm_AvramDividend_Classical_avram_wave8_21_original_zero_horizon_full_stieltjes_mass_even_immediate_ruin
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hx : 0 ≤ x)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (hR : ∀ᵐ w ∂P, ruinTime X x D w=0) :
    LoeffenRenaud2010.strategyValue X q x S K D = ((x+S : ℝ) : EReal) := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hp : paymentTimes (0 : ℝ≥0∞) = ({0} : Set ℝ) := by
    ext y
    change (0 ≤ y ∧ (y=0 ∨ ENNReal.ofReal y < 0)) ↔ y=0
    simp only [not_lt_zero,or_false]
    exact ⟨And.right,fun h => ⟨h.symm ▸ le_rfl,h⟩⟩
  have hdiv : dividendValue X q x D=ENNReal.ofReal x := by
    unfold dividendValue
    rw [show ENNReal.ofReal x = ∫⁻ _ : Ω, ENNReal.ofReal x ∂P by simp]
    apply lintegral_congr_ae
    filter_upwards [hR] with w hw
    have H := AvramDividend.Classical.avram_wave8_21_original_zero_horizon_full_stieltjes_mass_even_immediate_ruin X x D hD.1 w
    have hh := LoeffenRenaud2010.Bridges.actual_zero_ruin_initial_liquidation X x hx D hD w hw
    rw [hw,hp,show ({0} : Set ℝ) ∩ Iic 0={0} from inter_eq_left.mpr (by simp),hh.1] at H
    rw [hw,hp,← H]
    calc
      _ = ∫⁻ _ in ({0} : Set ℝ), (1 : ℝ≥0∞) ∂dividendMeasure D w := by
        apply setLIntegral_congr_fun (measurableSet_singleton _)
        intro t ht
        rw [mem_singleton_iff.mp ht]
        simp
      _ = _ := by simp
  have hZ : LoeffenRenaud2010.discountedTerminal X q x S K D =ᵐ[P] fun _ => S := by
    filter_upwards [hR] with w hw
    have hh := LoeffenRenaud2010.Bridges.actual_zero_ruin_initial_liquidation X x hx D hD w hw
    simp [LoeffenRenaud2010.discountedTerminal,hw,hh.2]
  have hpos : (∫⁻ w, ENNReal.ofReal (LoeffenRenaud2010.discountedTerminal X q x S K D w) ∂P)
      = ENNReal.ofReal S := by
    rw [show ENNReal.ofReal S = ∫⁻ _ : Ω, ENNReal.ofReal S ∂P by simp]
    apply lintegral_congr_ae
    filter_upwards [hZ] with w hw
    rw [hw]
  have hneg : (∫⁻ w, ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w) ∂P)
      = ENNReal.ofReal (-S) := by
    rw [show ENNReal.ofReal (-S) = ∫⁻ _ : Ω, ENNReal.ofReal (-S) ∂P by simp]
    apply lintegral_congr_ae
    filter_upwards [hZ] with w hw
    rw [hw]
  unfold LoeffenRenaud2010.strategyValue
  simp only [if_neg (not_lt_of_ge hx),hdiv,hpos,hneg,ENNReal.ofReal_ne_top,if_false]
  rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
    ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
    ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top]
  rw [← EReal.coe_add,← EReal.coe_sub]
  congr 1
  rw [ENNReal.toReal_ofReal hx,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
  by_cases hs : 0 ≤ S
  · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
    ring
  · rw [max_eq_right (le_of_not_ge hs),max_eq_left (neg_nonneg.mpr (le_of_not_ge hs))]
    ring
