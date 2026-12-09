-- Prove2me | solution 1 for Noba2021.Bridges.expectedCashCumulativeDominatedLimitGeneral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:54:08.29689+00:00
-- url     : https://prove2.me/submissions/a1c8b4b8-9cf5-42c6-ac19-a971212ad511

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_2c.hex_23.Thm_Noba2021_Bridges_cashCumulativeDominatedLimitGeneral
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A D : ℝ≥0 → Ω → ℝ) (An : ℕ → ℝ≥0 → Ω → ℝ)
    (hDm : ∀ t, Measurable (D t)) (hM : ∀ n t, Measurable (An n t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hD : ∀ᵐ ω ∂P, Monotone (fun t => D t ω) ∧ 0 ≤ D 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => D s ω) (Ici t) t)
    (hAn : ∀ n, ∀ᵐ ω ∂P, Monotone (fun t => An n t ω) ∧ 0 ≤ An n 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => An n s ω) (Ici t) t)
    (hC : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => An n t ω) atTop (𝓝 (A t ω)) ∧ ∀ n, An n t ω ≤ D t ω)
    (q : ℝ) (hq : 0 < q)
    (hF : (∫⁻ ω, discountedIntegral q (fun t => D t ω) ∂P) < ⊤) :
    Tendsto (fun n => ∫⁻ ω, discountedIntegral q (fun t => An n t ω) ∂P) atTop
      (𝓝 (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P)) := by
  let JD (ω : Ω) := discountedIntegral q (fun t => D t ω)
  let Jn (n : ℕ) (ω : Ω) := discountedIntegral q (fun t => An n t ω)
  have hAn' := ae_all_iff.mpr hAn
  have hJ : AEMeasurable JD P := Noba2021.Bridges.perpetualCashMeasurable P D hDm hD q
  have hf : ∀ᵐ ω ∂P, JD ω < ⊤ := ae_lt_top' hJ hF.ne
  refine tendsto_lintegral_of_dominated_convergence' JD (fun n => ?_) (fun n => ?_) hF.ne ?_
  · exact Noba2021.Bridges.perpetualCashMeasurable P (An n) (hM n) (hAn n) q
  · filter_upwards [hD,hAn n,hC] with ω ho hon h
    change discountedIntegral q (fun t => An n t ω) ≤ discountedIntegral q (fun t => D t ω)
    rw [Noba2021.Bridges.cashCumulativeLaplace _ hon.1 hon.2.1 hon.2.2 q hq,
      Noba2021.Bridges.cashCumulativeLaplace _ ho.1 ho.2.1 ho.2.2 q hq]
    exact lintegral_mono (fun u => by gcongr; exact (h u.toNNReal).2 n)
  · filter_upwards [hA,hD,hAn',hC,hf] with ω ho hdo hon h hfin
    exact Noba2021.Bridges.cashCumulativeDominatedLimitGeneral (fun t => A t ω) (fun t => D t ω)
      (fun n t => An n t ω) ho.1 ho.2.1 ho.2.2 hon hdo.1 hdo.2.1 hdo.2.2 (fun n t => (h t).2 n) (fun t => (h t).1) q hq hfin
