-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.hc_u_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:21:45.750428+00:00
-- url     : https://prove2.me/submissions/b3757154-f48a-403b-bd7d-9ca6d2d7c98f

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {R : Ranks} (h : HCParam R) (i : ℕ) (hi : i + 1 < R.k) :
    h.u ⟨i + 1, hi⟩ + 1 ≤ h.u ⟨i, by omega⟩ := by
  have hi' : i < R.k - 1 := by omega
  have h1 := h.u_gt_v ⟨i, hi'⟩
  have h2 := h.v_gt_u ⟨i, hi'⟩
  obtain ⟨a, ha⟩ := h.u_half ⟨i + 1, hi⟩
  obtain ⟨b, hb⟩ := h.u_half ⟨i, by omega⟩
  obtain ⟨c, hc⟩ := h.v_int ⟨i, hi'⟩
  have e1 : (a : ℚ) + 1 / 2 < c := by
    have h2' : h.u ⟨i + 1, hi⟩ < h.v ⟨i, hi'⟩ := h2
    rw [ha, hc] at h2'
    exact h2'
  have e2 : (c : ℚ) < b + 1 / 2 := by
    have h1' : h.v ⟨i, hi'⟩ < h.u ⟨i, by omega⟩ := h1
    rw [hb, hc] at h1'
    exact h1'
  have f1 : a < c := by exact_mod_cast (show (a : ℚ) < c by linarith)
  have f2 : c < b + 1 := by exact_mod_cast (show (c : ℚ) < b + 1 by linarith)
  have f3 : ((a + 1 : ℤ) : ℚ) ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  push_cast at f3
  rw [ha, hb]
  linarith
end Formalism.MainNotions.flipTwoThree
