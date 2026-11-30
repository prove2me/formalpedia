-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.Dg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:05.20561+00:00
-- url     : https://prove2.me/submissions/b847f9e5-7568-46ed-966e-c450ba4f58d4

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_fa.hex_af.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_p_Dg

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
theorem _root_.solution (hp : Sys p) (a b : Fin n → C) : Dg p a * Dg p b = Dg p (a * b) := by
  conv_lhs => rw [Dg, Finset.sum_mul]
  simp only [smul_mul_assoc, p_Dg hp, smul_smul]
  simp [Dg, Pi.mul_apply]
end LateralTheory.DivDb.UnitFactorizationTheorem
