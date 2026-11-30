-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_b_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:48.026454+00:00
-- url     : https://prove2.me/submissions/ba5caa2c-67ac-47a5-ba27-3f71e436c98b

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (r y : ℕ) : (sdXi r y : ℝ) ≤ ((y : ℝ) + r) ^ (r - 1) * ((r - 1).factorial : ℝ)⁻¹ := by
  unfold sdXi
  have h := Nat.choose_le_pow_div (α := ℝ) (r - 1) (y + r - 1)
  rw [div_eq_mul_inv] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have h1 : ((y + r - 1 : ℕ) : ℝ) ≤ ((y + r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
  exact h1.trans_eq (by push_cast; ring)
end Formalism.MainNotions.ColumnSystems.Pf
