-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.EE_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:19:24.235763+00:00
-- url     : https://prove2.me/submissions/384e2dff-9111-4d5d-b093-b6136487da32

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_20.hex_6d.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_E_E_ne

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
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (i : {j // j ∈ Bk E r}) {j k : {j // j ∈ Bk E r}}
    (l : {j // j ∈ Bk E r}) (hjk : j ≠ k) : E i j * E k l = 0 :=
  E_E_ne hp hE (fun h => hjk (Subtype.ext h))
end LateralTheory.DivDb.UnitFactorizationTheorem
