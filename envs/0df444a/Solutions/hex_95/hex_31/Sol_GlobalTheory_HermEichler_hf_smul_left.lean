-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:56:22.998882+00:00
-- url     : https://prove2.me/submissions/8b418a3d-1a66-4d3c-8d6f-ff6733d2cb96

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.HermEichler
theorem _root_.solution (a : R) (v w : Fin n → R) : hf c J (a • v) w = a * hf c J v w := by
  simp [hf, smul_dotProduct]
end GlobalTheory.HermEichler
