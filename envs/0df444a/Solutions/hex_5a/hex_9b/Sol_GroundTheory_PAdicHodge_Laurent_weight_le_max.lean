-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.weight_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:42.816804+00:00
-- url     : https://prove2.me/submissions/90d34ce5-a17d-4b8d-bd16-214122dca59a

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler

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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ₁ ρ ρ₂ : ℝ} (h1 : 0 < ρ₁) (hle1 : ρ₁ ≤ ρ) (hle2 : ρ ≤ ρ₂) (x : K) (n : ℤ) :
    ‖x‖ * ρ ^ n ≤ max (‖x‖ * ρ₁ ^ n) (‖x‖ * ρ₂ ^ n) := by
  have hρ : 0 < ρ := h1.trans_le hle1
  rw [← mul_max_of_nonneg _ _ (norm_nonneg x)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
  rcases le_total 0 n with hn | hn
  · exact le_max_of_le_right (zpow_le_zpow_left₀ hn hρ.le hle2)
  · refine le_max_of_le_left ?_
    rw [show ρ ^ n = (ρ ^ (-n))⁻¹ by rw [zpow_neg, inv_inv],
      show ρ₁ ^ n = (ρ₁ ^ (-n))⁻¹ by rw [zpow_neg, inv_inv]]
    exact inv_anti₀ (by positivity) (zpow_le_zpow_left₀ (neg_nonneg.2 hn) h1.le hle1)
end GroundTheory.PAdicHodge.Laurent
