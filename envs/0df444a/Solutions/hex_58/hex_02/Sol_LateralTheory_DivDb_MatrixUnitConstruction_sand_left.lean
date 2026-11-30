-- Prove2me | solution 1 for LateralTheory.DivDb.MatrixUnitConstruction.sand_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:54:59.852251+00:00
-- url     : https://prove2.me/submissions/cc6d35d3-953d-4940-9539-d75f52fe0bb9

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Theorems.hex_d7.hex_37.Thm_LateralTheory_DivDb_MatrixUnitConstruction_idemL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.MatrixUnitConstruction
theorem _root_.solution (hp : Sys p) {i j : Fin n} {x : Mat C N} (h : p i * x * p j = x) : p i * x = x := by
  conv_lhs => rw [← h]
  simp only [mul_assoc, idemL hp i]
  simpa only [mul_assoc] using h
end LateralTheory.DivDb.MatrixUnitConstruction
