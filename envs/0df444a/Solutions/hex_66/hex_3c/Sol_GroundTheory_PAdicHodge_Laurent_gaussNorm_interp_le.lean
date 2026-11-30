-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_interp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:08:17.787873+00:00
-- url     : https://prove2.me/submissions/16977b6e-c6f8-4271-a969-2eb9f2de88a3

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Theorems.hex_86.hex_0a.Thm_GroundTheory_PAdicHodge_Laurent_weight_interp
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ₁ ρ₂ t : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hc1 : ConvergesAt a ρ₁)
    (hc2 : ConvergesAt a ρ₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gaussNorm a (ρ₁ ^ (1 - t) * ρ₂ ^ t) ≤ gaussNorm a ρ₁ ^ (1 - t) * gaussNorm a ρ₂ ^ t :=
  gaussNorm_le fun n => by
    rw [weight_interp h1 h2 n (norm_nonneg _)]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (hc1.le_gaussNorm n) (by linarith))
      (Real.rpow_le_rpow (by positivity) (hc2.le_gaussNorm n) ht0) (by positivity)
      (Real.rpow_nonneg (gaussNorm_nonneg h1) _)
end GroundTheory.PAdicHodge.Laurent
