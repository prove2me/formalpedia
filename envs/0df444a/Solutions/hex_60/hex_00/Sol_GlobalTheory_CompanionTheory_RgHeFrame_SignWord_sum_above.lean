-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgHeFrame.SignWord.sum_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:16:39.386184+00:00
-- url     : https://prove2.me/submissions/0f37a757-686f-4cda-9b45-0068f623413c

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParity
import Theorems.hex_1e.hex_1f.Thm_GlobalTheory_CompanionTheory_RgHeFrame_SignWord_sum_neg_one_pow
import Theorems.hex_f0.hex_34.Thm_GlobalTheory_CompanionTheory_RgHeFrame_SignWord_above_injective
import Theorems.hex_6c.hex_32.Thm_GlobalTheory_CompanionTheory_RgHeFrame_SignWord_above_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeFrame GlobalTheory.CompanionTheory.RgHeFrame.SignWord
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgHeFrame.SignWord
theorem _root_.solution (d : Fin (n + 1) → ℝ) (d' : Fin n → ℝ)
    (hv : Function.Injective (Sum.elim d d')) :
    ∑ x : Fin (n + 1) ⊕ Fin n, (-1 : ℤ) ^ above d d' (Sum.elim d d' x) = 1 := by
  have h := sum_neg_one_pow n
  rw [← above_image d d' hv,
    Finset.sum_image (fun x _ y _ h => above_injective d d' hv h)] at h
  exact h
end GlobalTheory.CompanionTheory.RgHeFrame.SignWord
