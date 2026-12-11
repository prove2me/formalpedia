-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.llPos_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:46:55.588747+00:00
-- url     : https://prove2.me/submissions/650d0e92-65f6-4b01-8e9b-840ff1c57053

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution (j : ℤ) {l l' : ℕ} (hl : l < (Fr.LLset j).card) (hl' : l' < (Fr.LLset j).card)
    (h : llPos Fr j l = llPos Fr j l') : l = l' := by
  unfold llPos at h
  have hl1 : l < ((Fr.LLset j).sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hl
  have hl2 : l' < ((Fr.LLset j).sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hl'
  rw [List.getD_eq_getElem _ _ hl1, List.getD_eq_getElem _ _ hl2] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h
end Formalism.MainNotions.Proposition5Numerics.DdG
