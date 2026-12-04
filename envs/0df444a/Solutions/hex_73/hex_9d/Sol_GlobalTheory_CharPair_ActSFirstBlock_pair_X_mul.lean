-- Prove2me | solution 1 for GlobalTheory.CharPair.ActSFirstBlock.pair_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:23:11.926585+00:00
-- url     : https://prove2.me/submissions/9b862f4c-2e84-4075-8bd0-b6ce831a6644

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_72.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlock
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_DefLift_BilFischer_pair_mul_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.ActSFirstBlock
open GlobalTheory.DefLift.BilFischer
namespace GlobalTheory.CharPair.ActSFirstBlock
theorem _root_.solution {σ : Type} [Fintype σ] (A B : MvPolynomial σ ℂ) (v : σ) :
    pair (X v * A) B = pair A (pderiv v B) := by
  rw [mul_comm, pair_mul_X]
end GlobalTheory.CharPair.ActSFirstBlock
