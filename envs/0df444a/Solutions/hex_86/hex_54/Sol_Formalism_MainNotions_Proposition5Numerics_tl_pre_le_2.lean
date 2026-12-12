-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.tl_pre_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:36.609156+00:00
-- url     : https://prove2.me/submissions/c058bc17-74e9-4004-bfa8-3995c35cea17

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Theorems.hex_b0.hex_e4.Thm_Formalism_MainNotions_Proposition5Numerics_ml_ll_le
import Theorems.hex_d1.hex_59.Thm_Formalism_MainNotions_Proposition5Numerics_fr_le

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
    (hu : u < nL j + r) : tlPos Fr nL ⁻¹' SLe j (posU Fr (nL j) (segZ j) u) = NSet nL j (u + 1) := by
  ext ⟨j', x⟩
  rcases x with l | m
  · rw [Set.mem_preimage]
    refine (ml_ll_le hV hnL j u hu j' l).trans ?_
    constructor
    · rintro ⟨rfl, h⟩
      exact Or.inl ⟨l, rfl, by omega⟩
    · rintro (⟨l', he, h⟩ | ⟨m', he, _⟩)
      · obtain ⟨rfl, he2⟩ := Sigma.mk.inj_iff.mp he
        cases he2
        exact ⟨rfl, by omega⟩
      · obtain ⟨rfl, he2⟩ := Sigma.mk.inj_iff.mp he
        cases he2
  · rw [Set.mem_preimage]
    refine (fr_le hV hnL j u hu j' m).trans ?_
    constructor
    · rintro ⟨rfl, h⟩
      exact Or.inr ⟨m, rfl, by omega⟩
    · rintro (⟨l', he, _⟩ | ⟨m', he, h⟩)
      · obtain ⟨rfl, he2⟩ := Sigma.mk.inj_iff.mp he
        cases he2
      · obtain ⟨rfl, he2⟩ := Sigma.mk.inj_iff.mp he
        cases he2
        exact ⟨rfl, by omega⟩
end Formalism.MainNotions.Proposition5Numerics
