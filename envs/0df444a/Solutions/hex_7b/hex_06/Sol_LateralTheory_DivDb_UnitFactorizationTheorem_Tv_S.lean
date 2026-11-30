-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.Tv_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:14.850119+00:00
-- url     : https://prove2.me/submissions/d88db9b9-0bca-438c-9610-02fa6f90d4d9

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
theorem _root_.solution (hp : Sys p) {u : Mat C N} (hu : u ∈ Tv A p) : u ∈ S A p :=
  ⟨u, hu, 1, fun _ => one_ne_zero, by rw [Dg_one hp, mul_one]⟩
end LateralTheory.DivDb.UnitFactorizationTheorem
