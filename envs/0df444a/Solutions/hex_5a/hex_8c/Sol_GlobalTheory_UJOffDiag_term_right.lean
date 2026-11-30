-- Prove2me | solution 1 for GlobalTheory.UJOffDiag.term_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:05.27775+00:00
-- url     : https://prove2.me/submissions/bdc4a998-560d-4d45-aad6-aa683bc55358

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
import Theorems.hex_a6.hex_1f.Thm_GlobalTheory_UJOffDiag_term_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.UJOffDiag
open Formalism.REAL
namespace GlobalTheory.UJOffDiag
theorem _root_.solution (z : ℂ) (e : Bool) :
    z * (if e then (1 : ℂ) else -1) * star z = ((sgn e * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show z * (if e then (1 : ℂ) else -1) * star z = star z * (if e then (1 : ℂ) else -1) * z by ring]
  exact term_left z e
end GlobalTheory.UJOffDiag
