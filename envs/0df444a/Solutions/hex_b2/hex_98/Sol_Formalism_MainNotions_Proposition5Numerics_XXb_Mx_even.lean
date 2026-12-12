-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.Mx_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:12.592088+00:00
-- url     : https://prove2.me/submissions/1a454c63-e3d1-4de8-8e8c-31aa32f12bfe

import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
import Theorems.hex_d6.hex_08.Thm_Formalism_MainNotions_Proposition5Numerics_posU_lt_iff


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
open Formalism.MainNotions.Proposition5Numerics.XXb
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
namespace Formalism.MainNotions.Proposition5Numerics.XXb
theorem _root_.solution {L₁ N₁' : ℕ} (hV : Fr.Valid L₁ N₁') (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ)
    (hu : u < Dt.nL j + r) (he : Even (pU p O Fr Dt j u)) :
    Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) = ka j (u + 1) 0 + 4 * (cP : ℤ) := by
  have hinj : ∀ a b, a < Dt.nL j + r → b < Dt.nL j + r → pU p O Fr Dt j a = pU p O Fr Dt j b → a = b := by
    intro a b ha hb hab
    unfold pU at hab
    rw [hnL j] at ha hb hab
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (ne_of_lt ((posU_lt_iff hV (segZ j) a b ha hb).mpr h1))
    · exact h1
    · exact absurd hab (ne_of_gt ((posU_lt_iff hV (segZ j) b a hb ha).mpr h1))
  have hex : ∃ u', u' < Dt.nL j + r ∧ pU p O Fr Dt j u' = pU p O Fr Dt j u := ⟨u, hu, rfl⟩
  have hc := Classical.choose_spec hex
  have heq : Classical.choose hex = u := hinj _ _ hc.1 hu hc.2
  unfold Mx
  rw [dif_pos hex, if_pos he, heq]
end Formalism.MainNotions.Proposition5Numerics.XXb
