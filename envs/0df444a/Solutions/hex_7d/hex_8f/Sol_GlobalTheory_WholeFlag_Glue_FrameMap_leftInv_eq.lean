-- Prove2me | solution 1 for GlobalTheory.WholeFlag.Glue.FrameMap.leftInv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:56.286655+00:00
-- url     : https://prove2.me/submissions/64048f36-c3d1-4f7e-8a7e-4538b2738740

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.FrameMap
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
namespace GlobalTheory.WholeFlag.Glue.FrameMap
theorem _root_.solution {S : Type} [CommRing S] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) S) (τ : Fin g → Fin (g + g)) :
    leftInv U τ = @HMul.hMul (Matrix (Fin g) (Fin g) S) (Matrix (Fin g) (Fin (g + g)) S) (Matrix (Fin g) (Fin (g + g)) S)
      Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (rowSel τ * U : Matrix (Fin g) (Fin g) S)⁻¹ (rowSel τ) := rfl
end GlobalTheory.WholeFlag.Glue.FrameMap
