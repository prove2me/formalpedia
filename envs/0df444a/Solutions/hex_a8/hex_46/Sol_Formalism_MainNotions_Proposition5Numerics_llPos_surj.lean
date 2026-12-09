-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.llPos_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:40:18.665928+00:00
-- url     : https://prove2.me/submissions/0d97e897-b554-4bb7-86d9-52975241acb7

import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj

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
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (j y : ℤ) (hy : y ∈ Fr.LLset j) : ∃ l, l < (Fr.LLset j).card ∧ llPos Fr j l = y := by
  have hm : y ∈ (Fr.LLset j).sort (· ≤ ·) := (Finset.mem_sort _).mpr hy
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i, by rwa [Finset.length_sort] at hi, ?_⟩
  unfold Formalism.MainNotions.TestSideWords.llPos
  rw [List.getD_eq_getElem _ _ hi, hiy]
end Formalism.MainNotions.Proposition5Numerics
