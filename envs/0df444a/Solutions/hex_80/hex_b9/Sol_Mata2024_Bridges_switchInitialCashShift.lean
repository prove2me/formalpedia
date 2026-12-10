-- Prove2me | solution 1 for Mata2024.Bridges.switchInitialCashShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:36:25.502497+00:00
-- url     : https://prove2.me/submissions/ed92e25e-b52c-483a-b585-2e60676c77ae

import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) [IsProbabilityMeasure (S.Pmap i)]
    (A : ℝ≥0 → Ω → ℝ) (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧
      0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    switchNPV S i (fun t ω => A t ω+δ) = switchNPV S i A+ENNReal.ofReal δ := by
  unfold switchNPV
  have H : ∀ᵐ ω ∂S.Pmap i, (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
      ∂pathMeasure (fun u => A u ω+δ)) =
    (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => A u ω)) +
      ENNReal.ofReal δ := by
    filter_upwards [hA] with ω ho
    have h := Noba2021.Bridges.initialAtomPolicyShift (fun t => A t ω)
      ho.1 ho.2.1 ho.2.2 δ hδ
    change (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
      ∂Noba2021.pathMeasure (fun u => A u ω+δ)) = _
    rw [h,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,lintegral_dirac]
    simp [discount]
  rw [lintegral_congr_ae H,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
