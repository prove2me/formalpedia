-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.digFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:28.614098+00:00
-- url     : https://prove2.me/submissions/887a27c1-eae6-410b-8ab2-9768fb6413bf

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_4f.hex_8e.Thm_Formalism_MainNotions_Proposition5Numerics_dg_inj
import Theorems.hex_53.hex_03.Thm_Formalism_MainNotions_Proposition5Numerics_dg_surj
import Theorems.hex_5e.hex_15.Thm_Formalism_MainNotions_Proposition5Numerics_digFacts_of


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
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hp : p.Prime) (O : Type) [CommRing O]
    [IsDomain O] [CharZero (KK O)] (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ) (L₁ N₁ : ℕ)
    (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hJ : J = Fr.J) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card)
    (d : Fin n' → ℕ) (hd : ∀ s, s ∉ Fr.TT → d s = 0) : DigFacts Fr p O hk nL d :=
  digFacts_of Fr p O hk nL hp.pos (dg_inj hV hr hJ hnL) (dg_surj hV hr hJ hnL) d hd
end Formalism.MainNotions.Proposition5Numerics
