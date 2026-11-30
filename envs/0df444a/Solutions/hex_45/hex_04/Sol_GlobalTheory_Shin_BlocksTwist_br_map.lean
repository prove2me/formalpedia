-- Prove2me | solution 1 for GlobalTheory.Shin.BlocksTwist.br_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:36.664457+00:00
-- url     : https://prove2.me/submissions/a439271a-812c-49ab-b144-3543dade41cd

import Mathlib
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjection
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_61.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlocksTwistedConjBlockUpperTriangular
import Theorems.hex_1a.hex_6c.Thm_GlobalTheory_Shin_BlocksTwist_ent_map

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
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.BlocksTwist
namespace GlobalTheory.Shin.BlocksTwist
theorem _root_.solution {F : Type} [Field F] (t : F →+* F) (a b : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    br a b (M.map t) = (br a b M).map t := by
  ext i j; simp [br, ent_map]
end GlobalTheory.Shin.BlocksTwist
