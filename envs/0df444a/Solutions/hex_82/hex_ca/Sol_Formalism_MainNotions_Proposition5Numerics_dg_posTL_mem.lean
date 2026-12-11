-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.dg_posTL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T04:58:41.286245+00:00
-- url     : https://prove2.me/submissions/d2859bdc-1260-42c4-8844-08b5bd06c5ca

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_86.hex_05.Thm_Formalism_MainNotions_Proposition5Numerics_dg_fr_le
import Theorems.hex_cf.hex_15.Thm_Formalism_MainNotions_Proposition5Numerics_frame_end_lt_next_start
import Theorems.hex_b3.hex_7e.Thm_Formalism_MainNotions_Proposition5Numerics_dg_llPos_mem
import Theorems.hex_f9.hex_81.Thm_Formalism_MainNotions_Proposition5Numerics_dg_mem_LL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (x : TL J nL r) :
    Fr.fr (segZ x.1 - 1) (r - 1) < posTL Fr x ∧ posTL Fr x ≤ Fr.fr (segZ x.1) (r - 1) := by
  obtain ⟨j, l | m⟩ := x
  · have hl : l.val < (Fr.LLset (segZ j)).card := by rw [← hnL j]; exact l.2
    have hmem := dg_mem_LL.mp (dg_llPos_mem (segZ j) l.val hl)
    refine ⟨hmem.1.1, ?_⟩
    exact le_trans hmem.1.2.le (dg_fr_le hV _ (Nat.zero_le _) (by omega))
  · refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (frame_end_lt_next_start hV (segZ j)) (dg_fr_le hV _ (Nat.zero_le _) (by omega))
    · exact dg_fr_le hV _ (by omega) (by omega)
end Formalism.MainNotions.Proposition5Numerics
