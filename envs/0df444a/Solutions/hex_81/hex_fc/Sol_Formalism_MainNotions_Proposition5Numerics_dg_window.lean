-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.dg_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:51.343+00:00
-- url     : https://prove2.me/submissions/8ed959e5-01db-4bca-a7e1-0feda49bdd15

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_27.hex_9d.Thm_Formalism_MainNotions_Proposition5Numerics_dg_z_mono
import Theorems.hex_82.hex_ca.Thm_Formalism_MainNotions_Proposition5Numerics_dg_posTL_mem
import Theorems.hex_7d.hex_7f.Thm_Formalism_MainNotions_Proposition5Numerics_dg_segZ_range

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
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hJ : J = Fr.J) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card)
    (x : TL J nL r) :
    Fr.fr (-1) (r - 1) + 1 ≤ posTL Fr x ∧ posTL Fr x < Fr.fr (-1) (r - 1) + 1 + n' := by
  have hm := dg_posTL_mem hV hr hnL x
  have hs := dg_segZ_range x.1
  have hmono := (dg_z_mono hV hr).monotone
  have hJ' : (J : ℤ) = (Fr.J : ℤ) := by rw [hJ]
  have h1 : Fr.fr (-1) (r - 1) ≤ Fr.fr (segZ x.1 - 1) (r - 1) := hmono (by omega)
  have h2 : Fr.fr (segZ x.1) (r - 1) ≤ Fr.fr (-1 + (Fr.J : ℤ)) (r - 1) := hmono (by omega)
  have h3 := hV.2.1 (-1) (r - 1)
  constructor <;> omega
end Formalism.MainNotions.Proposition5Numerics
