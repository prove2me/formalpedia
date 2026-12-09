-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.fundedDividendIntegrableBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:41.460604+00:00
-- url     : https://prove2.me/submissions/b3fa2e46-143c-47f5-9ac1-bb6b0bd0f5fc

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_fa.hex_23.Thm_Renaud2019_Parisian_Bridges_fundedPaymentCap
import Theorems.hex_c1.hex_de.Thm_AvramDividend_Classical_bv_actual_levy_drift_upper_ae_all_times
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian Renaud2019.Parisian.Bridges
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : L.BoundedVariation) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (t : ℝ≥0) :
    Integrable (D t) P := by
  letI : IsProbabilityMeasure P := L.isProbability
  let K := |x|+(t:ℝ)*|L.drift|
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (mul_nonneg t.coe_nonneg (abs_nonneg _))
  have hm : Measurable (D t) := (hD.1.2.2.2 t).mono (𝓕.le t) le_rfl
  refine (integrable_const K).mono' hm.aestronglyMeasurable ?_
  filter_upwards [bv_actual_levy_drift_upper_ae_all_times L hBV] with ω hω
  have h0 : 0 ≤ D t ω := by
    simpa only [hD.1.1 ω] using hD.1.2.1 ω (show (0:ℝ≥0) ≤ t from bot_le)
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  have hbound : ∀ s ≤ t, x + L.X s ω ≤ K := by
    intro s hs
    have H := hω s
    have H₁ := mul_le_mul_of_nonneg_left (le_abs_self L.drift) s.coe_nonneg
    have H₂ := mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ t from hs) (abs_nonneg L.drift)
    dsimp [K]
    linarith [le_abs_self x]
  have he : D t ω ≤ rightLimit D t ω := by
    exact le_csInf (Set.range_nonempty _) (fun y ⟨r, hr⟩ => hr ▸ hD.1.2.1 ω r.2.le)
  exact he.trans (fundedPaymentCap L x D hD ω t K hK hbound)
