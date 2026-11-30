-- Prove2me | solution 1 for GlobalTheory.SeqCx.OneTermEnd.slicePr_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:50:47.47434+00:00
-- url     : https://prove2.me/submissions/86e98038-e84a-42cd-9dd8-ca625db573fd

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsBdOfVbdEqOfOneTermCycle
import Theorems.hex_ab.hex_dd.Thm_GlobalTheory_SeqCx_OneTermEnd_lc_single_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.OneTermEnd
open GlobalTheory.SeqCx
open Classical
namespace GlobalTheory.SeqCx.OneTermEnd
theorem _root_.solution (V W : Type) (w w' : List W) (x : List V →₀ ℤ) :
    slicePr V W w (Finsupp.mapDomain (fun l => (l, w')) x) = if w' = w then x else 0 := by
  unfold slicePr
  rw [Finsupp.linearCombination_mapDomain]
  split_ifs with h
  · simp [Function.comp_def, h, lc_single_one]
  · simp only [Function.comp_def, h, if_false]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg, add_zero]
    | single l c => simp [Finsupp.linearCombination_single]
end GlobalTheory.SeqCx.OneTermEnd
