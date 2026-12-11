-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.exists_llPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:28.217494+00:00
-- url     : https://prove2.me/submissions/9fedce2a-7334-4487-96db-e1b214335e89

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
theorem _root_.solution (j x : ℤ) (hx : x ∈ Fr.LLset j) :
    ∃ l, l < (Fr.LLset j).card ∧ llPos Fr j l = x := by
  have hx' : x ∈ (Fr.LLset j).sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
  obtain ⟨l, hl, hlx⟩ := List.getElem_of_mem hx'
  refine ⟨l, by rwa [Finset.length_sort] at hl, ?_⟩
  unfold llPos
  rw [List.getD_eq_getElem _ _ hl, hlx]
end Formalism.MainNotions.Proposition5Numerics.DdG
