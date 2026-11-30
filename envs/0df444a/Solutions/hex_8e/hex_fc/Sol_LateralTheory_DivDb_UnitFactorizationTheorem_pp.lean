-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.pp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:03.781561+00:00
-- url     : https://prove2.me/submissions/394a09e0-ae7c-4913-8147-01a3e97351f2

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (i j : Fin n) : p i * p j = if i = j then p i else 0 := by
  split_ifs with h
  · subst h; exact (hp.1.idem i).eq
  · exact hp.1.ortho h
end LateralTheory.DivDb.UnitFactorizationTheorem
