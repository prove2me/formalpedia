-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.char_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:36:50.253369+00:00
-- url     : https://prove2.me/submissions/71b73276-ddb1-4148-9638-ca5bce96a9ef

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
namespace PI.XgCTieBrWork.Chars
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (ρ : Representation k G (Fin n → k)) (x : G) :
    ρ.character x = Matrix.trace (LinearMap.toMatrix' (ρ x)) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n)),
    LinearMap.toMatrix_eq_toMatrix']
end PI.XgCTieBrWork.Chars
