-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiffAt_oscS_4ee900e42b72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:55.493907+00:00
-- url     : https://prove2.me/submissions/cd3c92ce-36e2-405f-ba80-0830da31e2f2

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
theorem _root_.solution {u : ℂ} (hu : u ≠ 0) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) oscS u := by
  have hne : ‖u‖ ^ 2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : ℂ => Real.log (‖v‖ ^ 2)) u :=
    (contDiff_norm_sq ℝ).contDiffAt.log hne
  exact Real.contDiff_sin.contDiffAt.comp u (contDiffAt_const.mul h1)
end GroundTheory.Heights₂.Heights.LowerBoundFree.Taut
