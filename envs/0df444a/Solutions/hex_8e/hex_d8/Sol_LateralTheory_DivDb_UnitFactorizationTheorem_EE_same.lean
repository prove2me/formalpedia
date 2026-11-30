-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.EE_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:12.962132+00:00
-- url     : https://prove2.me/submissions/3582e894-79cb-40a8-afb8-db790d0a26bb

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_60.hex_9a.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_EK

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
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hE : MUnits A p E) (i j l : {j // j ∈ Bk E r}) : E i j * E j l = E i l :=
  (hE.2.2.2.2.1 i j l (EK hE i j) (EK hE j l)).1
end LateralTheory.DivDb.UnitFactorizationTheorem
