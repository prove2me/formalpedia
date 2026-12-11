-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.dg_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:09:36.71879+00:00
-- url     : https://prove2.me/submissions/cc5a06b4-1d94-432c-a6ed-36a52f289fc4

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_31.hex_c8.Thm_Formalism_MainNotions_Proposition5Numerics_dg_posOf_inj
import Theorems.hex_58.hex_ea.Thm_Formalism_MainNotions_Proposition5Numerics_dg_posTL_inj
import Theorems.hex_81.hex_fc.Thm_Formalism_MainNotions_Proposition5Numerics_dg_window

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
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}
variable {Fr}
variable {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hJ : J = Fr.J) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) :
    Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x) := by
  intro x y hxy
  have hx := dg_window hV hr hJ hnL x
  have hy := dg_window hV hr hJ hnL y
  exact dg_posTL_inj hV hr hnL (dg_posOf_inj hx hy hxy)
end Formalism.MainNotions.Proposition5Numerics
