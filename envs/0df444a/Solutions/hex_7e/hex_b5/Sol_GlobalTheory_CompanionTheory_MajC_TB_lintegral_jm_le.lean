-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.TB.lintegral_jm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:38.337635+00:00
-- url     : https://prove2.me/submissions/d6a20c6a-6542-47e4-9800-baf4c081234e

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_5c.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBound
import Theorems.hex_1b.hex_c8.Thm_GlobalTheory_CompanionTheory_MajC_TB_const_eq
import Theorems.hex_b6.hex_c9.Thm_GlobalTheory_CompanionTheory_MajC_TB_jm_le_kern
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TB
namespace GlobalTheory.CompanionTheory.MajC.TB
theorem _root_.solution : ∀ (ε K : ℝ), 0 < ε → 0 ≤ K →
    (∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern (2 * ε) T₀ z) ≤ ENNReal.ofReal K) →
    ∀ N : ℕ, 2 * ε ≤ N → ∀ (h : M22) (a b : ℂ), a ≠ 0 → 0 < dt h → 0 < ‖eta h‖ →
    ∫⁻ t : ℂ, ENNReal.ofReal (jm N h t a b) ≤
      ENNReal.ofReal (K * ‖a‖ ^ (-ε) * dt h ^ (-2 + ε) * ‖eta h‖ ^ (-2 + 2 * ε) *
        ((1 + ‖h‖) ^ N)⁻¹ * ((1 + ‖b‖ * ‖eta h‖) ^ N)⁻¹) := by
  intro ε K hε hK hker N hN h a b ha hD hE
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨C, hC⟩ : ∃ C, C = (dt h ^ 2 * ‖eta h‖ ^ 2)⁻¹ * (dt h * ‖eta h‖ ^ 2 / ‖a‖) ^ ε *
      ((1 + ‖h‖) ^ N)⁻¹ * ((1 + ‖b‖ * ‖eta h‖) ^ N)⁻¹ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    have : 0 ≤ (dt h * ‖eta h‖ ^ 2 / ‖a‖) ^ ε := Real.rpow_nonneg (by positivity) _
    positivity
  have hT₀ : 0 < √(‖a‖ * dt h) := Real.sqrt_pos.mpr (mul_pos hA hD)
  calc ∫⁻ t : ℂ, ENNReal.ofReal (jm N h t a b)
      ≤ ∫⁻ t : ℂ, ENNReal.ofReal C * ENNReal.ofReal (kern (2 * ε) (√(‖a‖ * dt h)) t) := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul hC0, hC]
        exact ENNReal.ofReal_le_ofReal (jm_le_kern hε hN h a b t ha hD hE)
    _ = ENNReal.ofReal C * ∫⁻ t : ℂ, ENNReal.ofReal (kern (2 * ε) (√(‖a‖ * dt h)) t) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal K := by gcongr; exact hker _ hT₀
    _ = ENNReal.ofReal (C * K) := (ENNReal.ofReal_mul hC0).symm
    _ = _ := by
        congr 1
        rw [hC, const_eq hA hD hE]
        ring
end GlobalTheory.CompanionTheory.MajC.TB
