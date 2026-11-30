-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.X_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:13:58.104436+00:00
-- url     : https://prove2.me/submissions/073c82f9-2f54-41f0-a32e-d6d7587b1aef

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
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hE : MUnits A p E) (D : {j // j ∈ Bk E r} → C) :
    X E r (Matrix.diagonal D) = ∑ i : {j // j ∈ Bk E r}, D i • p i := by
  simp [X, Matrix.diagonal_apply, ite_smul, hE.2.1]
end LateralTheory.DivDb.UnitFactorizationTheorem
