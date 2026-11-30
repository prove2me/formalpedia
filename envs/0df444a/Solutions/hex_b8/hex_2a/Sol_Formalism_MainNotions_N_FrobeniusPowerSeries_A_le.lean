-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.A_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:02:20.366938+00:00
-- url     : https://prove2.me/submissions/6c514d8a-10fe-4b59-b356-2d691c9163b3

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h η H : ℕ) (hH : H ≤ h + η) (A : ℝ)
    (hA : A ≤ (H : ℝ) / ((l : ℝ) - 1) + 1) :
    A ≤ ((h : ℝ) + η) / ((l : ℝ) - 1) + 1 := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  have h1 : (0:ℝ) < (l:ℝ) - 1 := by linarith
  have hHr : (H:ℝ) ≤ (h:ℝ) + η := by exact_mod_cast hH
  have e1 : (H:ℝ) / ((l:ℝ) - 1) = (H:ℝ) * ((l:ℝ) - 1)⁻¹ := div_eq_mul_inv _ _
  have e2 : ((h:ℝ) + η) / ((l:ℝ) - 1) = ((h:ℝ) + η) * ((l:ℝ) - 1)⁻¹ := div_eq_mul_inv _ _
  have p : (0:ℝ) ≤ ((l:ℝ) - 1)⁻¹ := inv_nonneg.mpr h1.le
  have := mul_le_mul_of_nonneg_right hHr p
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
