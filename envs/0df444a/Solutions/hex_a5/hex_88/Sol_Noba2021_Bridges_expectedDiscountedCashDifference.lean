-- Prove2me | solution 1 for Noba2021.Bridges.expectedDiscountedCashDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:23:02.855312+00:00
-- url     : https://prove2.me/submissions/00607a7e-c2b4-441a-a005-c8403ac32532

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cf.hex_78.Thm_Noba2021_Bridges_discountedCashPathAdd
import Theorems.hex_35.hex_b5.Thm_Noba2021_Bridges_discountedCashPathScale
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, Measurable (B t))
    (hB : ∀ᵐ ω ∂P, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t)
    (hD : ∀ᵐ ω ∂P, Monotone (fun t => A t ω-B t ω) ∧ 0 ≤ A 0 ω-B 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω-B s ω) (Ici t) t)
    (q ε : ℝ) (hq : 0 < q) (hε : 0 < ε)
    (hf : (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    let V (C : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, discountedIntegral q (fun t => C t ω) ∂P
    ((V A).toReal-(V B).toReal)/ε = (V (fun t ω => (A t ω-B t ω)/ε)).toReal := by
  dsimp only
  let D (t : ℝ≥0) (ω : Ω) := A t ω-B t ω
  let V (C : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, discountedIntegral q (fun t => C t ω) ∂P
  have hBv := Noba2021.Bridges.perpetualCashMeasurable P B hBm hB q
  have H : V A = V B+V D := by
    unfold V
    rw [← lintegral_add_left' hBv]
    apply lintegral_congr_ae
    filter_upwards [hB,hD] with ω hb hd
    have H := Noba2021.Bridges.discountedCashPathAdd (fun t => B t ω) (fun t => D t ω)
      hb.1 hb.2.1 hb.2.2 hd.1 hd.2.1 hd.2.2 q
    have he : (fun t => B t ω+D t ω) = (fun t => A t ω) := by
      funext t
      dsimp [D]
      ring
    rwa [he] at H
  have hn : V B ≠ ⊤ ∧ V D ≠ ⊤ := by
    have h := hf.ne
    change V A ≠ ⊤ at h
    rw [H,ENNReal.add_ne_top] at h
    exact h
  have He : V (fun t ω => D t ω/ε) = ENNReal.ofReal ε⁻¹ * V D := by
    unfold V
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [hD] with ω hd
    have H := Noba2021.Bridges.discountedCashPathScale (fun t => D t ω) hd.1 hd.2.1 hd.2.2
      q ε⁻¹ hq (inv_nonneg.mpr hε.le)
    simpa only [div_eq_mul_inv,mul_comm] using H
  change ((V A).toReal-(V B).toReal)/ε = (V (fun t ω => D t ω/ε)).toReal
  rw [H,He,ENNReal.toReal_add hn.1 hn.2,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)]
  simp only [add_sub_cancel_left,div_eq_mul_inv,mul_comm]
