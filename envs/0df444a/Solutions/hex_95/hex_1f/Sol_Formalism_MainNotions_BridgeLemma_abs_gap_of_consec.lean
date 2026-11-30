-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.abs_gap_of_consec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:22.540783+00:00
-- url     : https://prove2.me/submissions/a34deeb1-eba1-4716-bfe9-baf761e47fc7

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Theorems.hex_c4.hex_45.Thm_Formalism_MainNotions_BridgeLemma_lt_gap_of_consec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {N : ℕ} (lam : Fin N → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (h : ∀ (i : Fin N) (h : i.1 + 1 < N), G < lam i - lam ⟨i.1 + 1, h⟩) (a b : Fin N) (hab : a ≠ b) :
    G < |lam a - lam b| := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact lt_of_lt_of_le (lt_gap_of_consec lam G hG h a b hlt) (le_abs_self _)
  · rw [abs_sub_comm]
    exact lt_of_lt_of_le (lt_gap_of_consec lam G hG h b a hlt) (le_abs_self _)
end Formalism.MainNotions.BridgeLemma
