-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.sigma_j_numerical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:30.294588+00:00
-- url     : https://prove2.me/submissions/d1f205f6-5d40-495d-bad6-729f69fcd224

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatSigJNum := by
  unfold StatSigJNum
  intro ℓ hℓ j y r hj
  have hℓR : (3:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hq : (0:ℝ) < (ℓ:ℝ) - 1 := by linarith
  have hP : (0:ℝ) < (ℓ:ℝ) ^ (j - 1) := pow_pos (by linarith) _
  rw [← div_div]
  set Y := (y:ℝ) / (ℓ:ℝ) ^ (j - 1) with hYdef
  have e1 : (r:ℝ) * ℓ / ((ℓ:ℝ) - 1) - Y / ((ℓ:ℝ) - 1) = ((ℓ:ℝ) * r - Y) / ((ℓ:ℝ) - 1) := by
    ring
  rcases le_total ((ℓ:ℝ) * r - Y) 0 with h | h
  · rw [max_eq_left h]
    have h8 : 0 ≤ (-((ℓ:ℝ) * r - Y)) / ((ℓ:ℝ) - 1) := div_nonneg (by linarith) hq.le
    have h9 : (-((ℓ:ℝ) * r - Y)) / ((ℓ:ℝ) - 1) = -(((ℓ:ℝ) * r - Y) / ((ℓ:ℝ) - 1)) := by ring
    linarith
  · rw [max_eq_right h]
    have h8 : ((ℓ:ℝ) * r - Y) / ((ℓ:ℝ) - 1) ≤ (ℓ:ℝ) * r - Y := div_le_self h (by linarith)
    linarith
end Formalism.RepresentationBoundsCohomology.N2
