-- Prove2me | solution 1 for GlobalTheory.TypeCharacterConjugateInverse.blockTriangular_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:50:27.259056+00:00
-- url     : https://prove2.me/submissions/1e3cf380-44c3-43e5-a629-99d7ed7e5e09

import Mathlib
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverseStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.TypeCharacterConjugateInverse
namespace GlobalTheory.TypeCharacterConjugateInverse
theorem _root_.solution {r : ℕ} {k : Type} [Field k] {b : Fin r → Fin r} (z : GL (Fin r) k)
    (hz : (z : Matrix (Fin r) (Fin r) k).BlockTriangular b) :
    ((z⁻¹ : GL (Fin r) k) : Matrix (Fin r) (Fin r) k).BlockTriangular b := by
  letI := z.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hz
end GlobalTheory.TypeCharacterConjugateInverse
