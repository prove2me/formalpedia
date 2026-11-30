-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.bb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:54:01.281226+00:00
-- url     : https://prove2.me/submissions/9d7c2556-02a3-4807-8841-dd81a7d302fd

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_ef.hex_b8.Thm_LateralTheory_DivDb_RepPf_mem_blk
import Theorems.hex_04.hex_3b.Thm_P2M_LateralTheory_DivDb_RepPf_min__congr_7c769a257ba4
import Theorems.hex_13.hex_58.Thm_LateralTheory_DivDb_RepPf_bb_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}
namespace LateralTheory.DivDb.RepPf
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) {i j : Fin n}
    (hij : E i j ≠ 0) : bb E i = bb E j := by
  have e : blk E i = blk E j := by
    ext k
    rw [mem_blk, mem_blk]
    constructor
    · intro hki; exact (hM.2.2.2.2.1 k i j hki hij).2
    · intro hkj; exact (hM.2.2.2.2.1 k j i hkj (hM.2.2.2.1 i j hij)).2
  unfold bb
  rw [dif_pos (bb_spec hp hM i).1, dif_pos (bb_spec hp hM j).1]
  exact min'_congr _ _ e
end LateralTheory.DivDb.RepPf
