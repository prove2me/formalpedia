-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.card_TL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:13:00.937112+00:00
-- url     : https://prove2.me/submissions/c66fd589-3aed-480f-924b-b5dacd4f152e

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Theorems.hex_7b.hex_fd.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_seg
import Theorems.hex_7d.hex_72.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_inj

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
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
variable {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hJ : J = Fr.J) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) :
    Fintype.card (TL J nL r) ≤ Fr.TT.card := by
  classical
  have hinj := posTL_inj Fr hV hr hJ hnL
  calc Fintype.card (TL J nL r)
      = (Finset.univ.image fun x : TL J nL r => posOf n' (posTL Fr x)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Fr.TT.card := Finset.card_le_card (by
        intro y hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        exact (posTL_seg Fr hV hr hnL x).2.2)
end Formalism.MainNotions.Proposition5Numerics
