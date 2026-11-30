-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.one_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:17.095585+00:00
-- url     : https://prove2.me/submissions/bbd67461-d374-4067-9b66-1e0491bd8c03

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_b7.hex_8a.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Dg_one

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
variable {A : Subalgebra C (Mat C N)}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) : (1 : Mat C N) ∈ S A p :=
  ⟨1, one_mem _, 1, fun _ => one_ne_zero, by rw [Dg_one hp, one_mul]⟩
end LateralTheory.DivDb.UnitFactorizationTheorem
