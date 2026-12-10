-- Prove2me | solution 1 for Mata2024.Bridges.terminalOptMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:07:03.870658+00:00
-- url     : https://prove2.me/submissions/119abeff-7db2-4fe8-b9de-ff368579fa30

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q r β x : ℝ) (hr : 0 ≤ r)
    (w z : ℝ → ℝ) (hwz : ∀ y, w y ≤ z y) :
    terminalOpt M q r β x w ≤ terminalOpt M q r β x z := by
  apply iSup_mono
  intro π
  unfold terminalValue terminalReward
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr hr)
  apply EReal.sub_le_sub
  · apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    exact lintegral_mono (fun ω => lintegral_mono (fun t => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hwz _) (Real.exp_nonneg _))))
  · apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    exact lintegral_mono (fun ω => lintegral_mono (fun t => ENNReal.ofReal_le_ofReal
      (neg_le_neg (mul_le_mul_of_nonneg_left (hwz _) (Real.exp_nonneg _)))))
