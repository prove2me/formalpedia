-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertHeis.rowOf_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T19:13:27.449783+00:00
-- url     : https://prove2.me/submissions/db014099-5810-4709-b67c-5df5da889bc9

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_c1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeisenbergMatrixFacts
import Theorems.hex_64.hex_8c.Thm_GlobalTheory_InertZeta_mid_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertHeis
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {N : ℕ}
namespace GlobalTheory.CompanionTheory.InertHeis
theorem _root_.solution : rowOf (1 : GU σ (N + 2)) = 0 := by
  funext j
  show (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) L) 0 (mid j) = 0
  exact Matrix.one_apply_ne (mid_ne_zero j).symm
end GlobalTheory.CompanionTheory.InertHeis
