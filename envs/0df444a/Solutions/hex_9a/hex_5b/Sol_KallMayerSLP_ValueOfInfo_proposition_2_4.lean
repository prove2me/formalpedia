-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:26:50.939271+00:00
-- url     : https://prove2.me/submissions/f78726c1-2b8b-4876-986e-62f49b8f0114

import Mathlib
import Theorems.hex_96.hex_1a.Thm_KallMayerSLP_ValueOfInfo_proposition_2_2
import Theorems.hex_c3.hex_e6.Thm_KallMayerSLP_ValueOfInfo_proposition_2_3
import Definitions.hex_aa.hex_c3.Def_KallMayerSLP_ValueOfInfo_EVPI
import Definitions.hex_f4.hex_70.Def_KallMayerSLP_ValueOfInfo_VSS
import Definitions.hex_d2.hex_b3.Def_KallMayerSLP_ValueOfInfo_IsEVOptimal

open MeasureTheory
open KallMayerSLP.ValueOfInfo

theorem solution {r n₁ m₁ n₂ m₂ : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (hξ : ∀ j, MemLp (fun ξ : Fin r → ℝ => ξ j) 2 μ) :
    (∀ (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ) (c : Fin n₁ → ℝ)
        (T₀ : Matrix (Fin m₂) (Fin n₁) ℝ) (Tc : Fin r → Matrix (Fin m₂) (Fin n₁) ℝ)
        (W : Matrix (Fin m₂) (Fin n₂) ℝ) (h₀ : Fin m₂ → ℝ) (hc : Fin r → Fin m₂ → ℝ)
        (q : Fin n₂ → ℝ),
        let P := TwoStageSLP.ofRandomTh A b c T₀ Tc W h₀ hc q
        ∀ xhat, IsEVOptimal P μ xhat → VSS P μ xhat ≤ EEV P μ xhat - EV P μ) ∧
    (∀ (A : Matrix (Fin m₁) (Fin n₁) ℝ) (b : Fin m₁ → ℝ) (c : Fin n₁ → ℝ)
        (T : Matrix (Fin m₂) (Fin n₁) ℝ) (W : Matrix (Fin m₂) (Fin n₂) ℝ) (h₀ : Fin m₂ → ℝ)
        (hc : Fin r → Fin m₂ → ℝ) (q : Fin n₂ → ℝ),
        let P := TwoStageSLP.ofRandomH A b c T W h₀ hc q
        ∀ xhat, IsEVOptimal P μ xhat → EVPI P μ ≤ EEV P μ xhat - EV P μ) := by
  have h22 := proposition_2_2 (n₁ := n₁) (m₁ := m₁) (n₂ := n₂) (m₂ := m₂) μ hξ
  refine ⟨?_, ?_⟩
  · intro A b c T₀ Tc W h₀ hc q P xhat hx
    have h := (h22.2 A b c T₀ Tc W h₀ hc q).1
    exact EReal.sub_le_sub le_rfl h
  · intro A b c T W h₀ hc q P xhat hx
    have h1 : RS P μ ≤ EEV P μ xhat := (h22.1 P).2 xhat hx
    have h2 : EV P μ ≤ WS P μ := proposition_2_3 μ hξ A b c T W h₀ hc q
    exact EReal.sub_le_sub h1 h2
