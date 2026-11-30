-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.Expand.isOpen_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:22:51.59689+00:00
-- url     : https://prove2.me/submissions/135ea6ad-9d5c-43dd-925c-e495f8b8ab15

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
import Theorems.hex_fa.hex_c9.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_entry
import Theorems.hex_dc.hex_a8.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_det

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Expand
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SobGL.Expand
theorem _root_.solution : IsOpen (GLs n) :=
  isOpen_ne.preimage (contDiff_det (n := n) id contDiff_entry).continuous
end GlobalTheory.CompanionTheory.SobGL.Expand
