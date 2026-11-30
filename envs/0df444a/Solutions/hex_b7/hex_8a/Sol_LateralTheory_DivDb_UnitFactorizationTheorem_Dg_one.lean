-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.Dg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:35.685081+00:00
-- url     : https://prove2.me/submissions/5144d262-a7dc-44af-9b85-2040442a9901

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_a2.hex_1c.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_sum_p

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
theorem _root_.solution (hp : Sys p) : Dg p 1 = 1 := by simp [Dg, sum_p hp]
end LateralTheory.DivDb.UnitFactorizationTheorem
