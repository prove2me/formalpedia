-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutKapD.minusSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:12:59.022966+00:00
-- url     : https://prove2.me/submissions/82b7179f-d960-42f0-8b1c-a74506f57e8b

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemmaBridge
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Theorems.hex_89.hex_62.Thm_Formalism_MainNotions_DIV_CutKapD_aff2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutKapD
open Finset ConditionalKappaBounds.KapD
namespace Formalism.MainNotions.DIV.CutKapD
theorem _root_.solution (m t j : ℕ) (b : Fin m → ℚ) (e : ℚ) :
    ∑ c : Fin (m - j), aMinusC m t j b e c =
      (∑ c ∈ range (m - j), bbF m b (j + c)) - ((m - j : ℕ) : ℚ) * e -
        ((m - j : ℕ) : ℚ) * (((m - j : ℕ) : ℚ) + t) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun c => aMinusC m t j b e c) (m - j)]
  have hs : ∀ c : ℕ, aMinusC m t j b e c = bbF m b (j + c) + (-e - ((t : ℚ) + 1 + 2 * (c : ℚ)) / 2) := by
    intro c; unfold aMinusC bbF; ring
  rw [sum_congr rfl (fun c _ => hs c), sum_add_distrib, aff2]
  ring
end Formalism.MainNotions.DIV.CutKapD
