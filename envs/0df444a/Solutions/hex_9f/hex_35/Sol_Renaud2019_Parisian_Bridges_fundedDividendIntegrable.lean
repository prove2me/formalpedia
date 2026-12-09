-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.fundedDividendIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:12:00.009894+00:00
-- url     : https://prove2.me/submissions/0b8cdf9e-9e65-4a8e-86da-b91ab01493f7

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_fa.hex_23.Thm_Renaud2019_Parisian_Bridges_fundedPaymentCap
import Theorems.hex_23.hex_bf.Thm_AvramDividend_Classical_avram_f6_original_UBV_alltheta_finitehorizon_runningSup_exp_integrable
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian Renaud2019.Parisian.Bridges
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (t : ℝ≥0) :
    Integrable (D t) P := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hI : Integrable (fun ω => |x|+Real.exp (runningSup L t ω)) P := by
    refine (integrable_const _).add ?_
    simpa only [one_mul] using
      avram_f6_original_UBV_alltheta_finitehorizon_runningSup_exp_integrable L hBV 1 zero_le_one t
  have hm : Measurable (D t) := (hD.1.2.2.2 t).mono (𝓕.le t) le_rfl
  refine hI.mono' hm.aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
  have h0 : 0 ≤ D t ω := by
    simpa only [hD.1.1 ω] using hD.1.2.1 ω (show (0:ℝ≥0) ≤ t from bot_le)
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  have hbound : ∀ s ≤ t, x + L.X s ω ≤ |x|+Real.exp (runningSup L t ω) := by
    intro s hs
    have H := runningSup_monotone_and_path_le L ω
    have h1 := (H.2 s).trans (H.1 hs)
    have h2 := Real.add_one_le_exp (runningSup L t ω)
    linarith [le_abs_self x]
  have he : D t ω ≤ rightLimit D t ω := by
    exact le_csInf (Set.range_nonempty _) (fun y ⟨r, hr⟩ => hr ▸ hD.1.2.1 ω r.2.le)
  exact he.trans (fundedPaymentCap L x D hD ω t _ (add_nonneg (abs_nonneg _) (Real.exp_pos _).le) hbound)
