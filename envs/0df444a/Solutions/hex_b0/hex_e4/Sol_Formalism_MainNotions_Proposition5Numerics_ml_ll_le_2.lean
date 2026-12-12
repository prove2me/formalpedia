-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.ml_ll_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:59.444693+00:00
-- url     : https://prove2.me/submissions/470a3731-8282-4e73-9e74-8d834acffa80

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Theorems.hex_0a.hex_c4.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_le_iff__c87eac3a7463
import Theorems.hex_93.hex_3d.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_ll__b1a4dc74e412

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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ)
    (hu : u < nL j + r) (j' : ZMod J) (l : Fin (nL j')) :
    mlPos Fr nL (ML.ll j' l) ∈ SLe j (posU Fr (nL j) (segZ j) u) ↔ j' = j ∧ l.val ≤ u := by
  show (j' = j ∧ llPos Fr (segZ j') l.val ≤ _) ↔ _
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [← posU_ll' (Fr := Fr) (segZ j') (nL j') l.val l.isLt] at h
    exact (posU_le_iff' hV (segZ j') (nL j') (hnL j') l.val u (by omega) hu).mp h
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [← posU_ll' (Fr := Fr) (segZ j') (nL j') l.val l.isLt]
    exact (posU_le_iff' hV (segZ j') (nL j') (hnL j') l.val u (by omega) hu).mpr h
end Formalism.MainNotions.Proposition5Numerics
