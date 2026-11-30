-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.LeftTr.contDiffOn_Rw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:22:44.137521+00:00
-- url     : https://prove2.me/submissions/17da27cd-47ce-43d4-bf52-962fbc71de83

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_44.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateRightDerivative
import Theorems.hex_14.hex_c4.Thm_GlobalTheory_CompanionTheory_SobGL_LeftTr_contDiffOn_Rd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.LeftTr
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.SobGL.LeftTr
theorem _root_.solution {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n))
    (w : List (Idx n)) : ContDiffOn ℝ ∞ (Rw w f) (GLs n) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact contDiffOn_Rd ih (bs p)
end GlobalTheory.CompanionTheory.SobGL.LeftTr
