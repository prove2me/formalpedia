-- Prove2me | solution 1 for GlobalTheory.T.partial_fraction_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:32:04.477345+00:00
-- url     : https://prove2.me/submissions/3a3cbd58-121a-490e-9b35-a3f35ff5fd81

import Mathlib
import Definitions.hex_cf.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentity
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_13.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentityStatement
import Theorems.hex_9f.hex_60.Thm_GlobalTheory_CompanionTheory_RgHeFrame_pfDer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ), Function.Injective (Sum.elim d d') → ∀ i, 1 - ∑ j, pfR d d' j / (d i - d' j) ^ 2 = pfD d d' i := by
  first | exact @GlobalTheory.CompanionTheory.RgHeFrame.pfDer | exact GlobalTheory.CompanionTheory.RgHeFrame.pfDer | (intros; apply GlobalTheory.CompanionTheory.RgHeFrame.pfDer <;> assumption)
end _root_.GlobalTheory.T
