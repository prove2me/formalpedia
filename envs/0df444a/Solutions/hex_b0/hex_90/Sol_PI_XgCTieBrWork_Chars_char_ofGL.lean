-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.char_ofGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:57.277171+00:00
-- url     : https://prove2.me/submissions/1e7830a6-434c-4eef-93d2-aea444d89c48

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Theorems.hex_4c.hex_ab.Thm_PI_XgCTieBrWork_Chars_char_eq_trace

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
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (ρ : G →* GL (Fin n) k) (x : G) :
    (ofGL ρ).character x = Matrix.trace ((ρ x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  rw [char_eq_trace]
  show Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' _)) = _
  rw [LinearMap.toMatrix'_toLin']
  rfl
end PI.XgCTieBrWork.Chars
