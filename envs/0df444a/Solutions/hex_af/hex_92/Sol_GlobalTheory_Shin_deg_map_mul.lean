-- Prove2me | solution 1 for GlobalTheory.Shin.deg_map_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:53.849972+00:00
-- url     : https://prove2.me/submissions/9cfa6ee1-1eb1-4db9-bac0-d7ce43c830ea

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldFrobeniusPowStatement
import Definitions.hex_67.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphismStatement
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLFrobeniusPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
namespace GlobalTheory.Shin
theorem _root_.solution (L : List (ℕ × ℕ)) (c : ℕ) :
    deg (L.map fun p => (p.1, p.2 * c)) = deg L := by
  unfold deg
  rw [List.map_map]
  rfl
end GlobalTheory.Shin
