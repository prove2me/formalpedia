-- Prove2me | solution 1 for GlobalTheory.HermOpBound.c_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:14.526967+00:00
-- url     : https://prove2.me/submissions/7893bd47-e743-4473-aecd-335bc3e550d4

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
import Theorems.hex_2b.hex_7e.Thm_GlobalTheory_HermOpBound_one_le_norm_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
namespace GlobalTheory.HermOpBound
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (hQ : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ c * ‖v‖ ^ 2)
    (a : Fin n) : 0 ≤ c := by
  obtain ⟨h0, h1⟩ := hQ (Pi.single a 1)
  have := one_le_norm_single a
  by_contra hc
  push_neg at hc
  have h2 : c * ‖(Pi.single a (1:ℂ) : Fin n → ℂ)‖ ^ 2 ≤ c * 1 :=
    mul_le_mul_of_nonpos_left (by nlinarith) hc.le
  linarith
end GlobalTheory.HermOpBound
