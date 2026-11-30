-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.kap_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:04.984838+00:00
-- url     : https://prove2.me/submissions/04b4d6a0-f0dd-44ac-86e4-b4164c835912

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {ℓ ell ellmax g hh kap : ℕ} (hle : ell ≤ ellmax)
    (hk : kapOf ℓ (ellmax - 1) g hh ≤ (kap : ℝ)) :
    ((ell - 1 : ℕ) : ℝ) + 7 * (g : ℝ) * (((ell - 1 : ℕ) : ℝ) + 1 + 1 / ((ℓ : ℝ) - 1)) +
      3 * Real.logb ℓ (2 * (hh : ℝ)) ≤ (kap : ℝ) := by
  have h1 : ((ell - 1 : ℕ) : ℝ) ≤ ((ellmax - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hle 1
  have h2 : (0 : ℝ) ≤ 7 * (g : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add_right h1 1) (1 / ((ℓ : ℝ) - 1))) h2
  unfold kapOf at hk
  linarith
end Formalism.ExponentWindows.E.JumpSetWindowBounds
