-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exp_identity_b420883b93ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:59.746275+00:00
-- url     : https://prove2.me/submissions/3e385c08-524f-4184-bad1-6c1da3b48992

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (T : ℕ) (t G g₂ E φc : ℝ) (hG : 0 < G) (hg₂ : 0 < g₂) :
    g₂ * G ^ (D + T) * G ^ (-(t + 1)) *
        Real.exp (-(φc + Real.log g₂ + (D : ℝ) * Real.log G +
          ((T : ℝ) - 1 - t) * (Real.log G + Real.log E))) =
      Real.exp (-(φc + ((T : ℝ) - 1 - t) * Real.log E)) := by
  obtain ⟨a, rfl⟩ : ∃ a, g₂ = Real.exp a := ⟨_, (Real.exp_log hg₂).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, G = Real.exp b := ⟨_, (Real.exp_log hG).symm⟩
  rw [Real.log_exp, Real.log_exp, ← Real.rpow_natCast, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
