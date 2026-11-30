-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.DegData.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:17:25.056888+00:00
-- url     : https://prove2.me/submissions/6790300d-8bc2-4484-9d31-5b4884679893

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Theorems.hex_3b.hex_84.Thm_GlobalTheory_PowerSumSmul_psum_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
namespace DegData
theorem _root_.solution {j : ℕ} {q : ℝ} {r : ι → Fin N → ℝ} (h : DegData j q r) {c : ℝ} (hc : 0 ≤ c) :
    DegData j q (fun τ i => c * r τ i) := by
  obtain ⟨P, e, hP, hPe, h1, h2, h3⟩ := h
  refine ⟨c * P, c * e, mul_nonneg hc hP, ?_, fun τ m a b => ?_, fun τ => ?_, ?_⟩
  · nlinarith
  · rw [psum_smul]; exact mul_le_mul_of_nonneg_left (h1 τ m a b) hc
  · rw [psum_smul, h2, mul_zero]
  · simp only [psum_smul, ← Finset.mul_sum]; rw [← h3]; ring
end DegData
end GlobalTheory.PowerSumSmul
