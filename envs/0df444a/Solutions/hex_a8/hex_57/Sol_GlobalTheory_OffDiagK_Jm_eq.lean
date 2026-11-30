-- Prove2me | solution 1 for GlobalTheory.OffDiagK.Jm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:51:25.670337+00:00
-- url     : https://prove2.me/submissions/171bf547-40de-4e39-8fb3-f8380db2d441

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact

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
open GlobalTheory GlobalTheory.OffDiagK
namespace GlobalTheory.OffDiagK
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) :
    Jm ε = Matrix.diagonal (fun a => ((sgn ε a : ℝ) : ℂ)) := by
  unfold Jm sgn; congr 1; funext a; split_ifs <;> simp
end GlobalTheory.OffDiagK
