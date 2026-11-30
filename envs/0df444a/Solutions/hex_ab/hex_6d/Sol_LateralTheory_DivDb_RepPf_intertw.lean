-- Prove2me | solution 1 for LateralTheory.DivDb.RepPf.intertw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:57:28.723734+00:00
-- url     : https://prove2.me/submissions/0b76ce0e-803f-409f-be45-8a651974c310

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
import Theorems.hex_8b.hex_2f.Thm_LateralTheory_DivDb_RepPf_mul_E
import Theorems.hex_8b.hex_3e.Thm_LateralTheory_DivDb_RepPf_mul_T
import Theorems.hex_ed.hex_30.Thm_LateralTheory_DivDb_RepPf_T_mul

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
theorem _root_.solution {R : Subalgebra C (Mat C N)} (hp : Sys p) (hM : MUnits R p E) {a : Mat C N}
    (ha : a ∈ R) (w : Fin N → C) : a * T E w = T E w * rmat p E a := by
  ext x j
  rw [mul_T, T_mul, mul_E hp hM ha]
end LateralTheory.DivDb.RepPf
