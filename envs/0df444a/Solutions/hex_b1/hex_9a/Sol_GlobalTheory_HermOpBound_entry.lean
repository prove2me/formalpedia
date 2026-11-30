-- Prove2me | solution 1 for GlobalTheory.HermOpBound.entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:05:38.798786+00:00
-- url     : https://prove2.me/submissions/3725d83f-4488-421a-a09d-39ebb95f7ac1

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound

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
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    star (Pi.single a (1:ℂ) : Fin n → ℂ) ⬝ᵥ M *ᵥ (Pi.single b (1:ℂ)) = M a b := by
  have h : star (Pi.single a (1:ℂ) : Fin n → ℂ) = Pi.single a 1 := by
    ext i; by_cases hi : i = a <;> simp [Pi.single_apply, hi]
  rw [h, single_dotProduct]
  simp [mulVec, dotProduct, Pi.single_apply]
end GlobalTheory.HermOpBound
