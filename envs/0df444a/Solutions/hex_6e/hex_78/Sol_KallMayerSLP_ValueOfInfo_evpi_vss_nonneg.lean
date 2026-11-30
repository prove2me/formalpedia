-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.evpi_vss_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:37:49.307075+00:00
-- url     : https://prove2.me/submissions/f847f732-34aa-46d3-9f45-80332dfa3bd2

import Mathlib
import Theorems.hex_96.hex_1a.Thm_KallMayerSLP_ValueOfInfo_proposition_2_2
import Definitions.hex_aa.hex_c3.Def_KallMayerSLP_ValueOfInfo_EVPI
import Definitions.hex_f4.hex_70.Def_KallMayerSLP_ValueOfInfo_VSS
import Definitions.hex_d2.hex_b3.Def_KallMayerSLP_ValueOfInfo_IsEVOptimal

open MeasureTheory
open KallMayerSLP.ValueOfInfo

theorem solution {r n₁ m₁ n₂ m₂ : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (hξ : ∀ j, MemLp (fun ξ : Fin r → ℝ => ξ j) 2 μ) (P : TwoStageSLP r n₁ m₁ n₂ m₂) :
    ((¬ (RS P μ = ⊤ ∧ WS P μ = ⊤) ∧ ¬ (RS P μ = ⊥ ∧ WS P μ = ⊥)) → 0 ≤ EVPI P μ) ∧
    (∀ xhat, IsEVOptimal P μ xhat →
      (¬ (EEV P μ xhat = ⊤ ∧ RS P μ = ⊤) ∧ ¬ (EEV P μ xhat = ⊥ ∧ RS P μ = ⊥)) →
        0 ≤ VSS P μ xhat) := by
  have h22 := ((proposition_2_2 (n₁ := n₁) (m₁ := m₁) (n₂ := n₂) (m₂ := m₂) μ hξ).1 P)
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun xhat hx ⟨h1, h2⟩ => ?_⟩
  · unfold EVPI
    exact (EReal.sub_nonneg (not_and_or.1 h1) (not_and_or.1 h2)).2 h22.1
  · unfold VSS
    exact (EReal.sub_nonneg (not_and_or.1 h1) (not_and_or.1 h2)).2 (h22.2 xhat hx)
