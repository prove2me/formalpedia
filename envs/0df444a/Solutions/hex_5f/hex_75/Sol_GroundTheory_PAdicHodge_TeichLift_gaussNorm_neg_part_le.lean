-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gaussNorm_neg_part_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:43:23.619223+00:00
-- url     : https://prove2.me/submissions/7c0dc4f5-9adb-49d2-b379-6eeae2145c2f

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {c : T.B} {σ ρ C' : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C')
    (hc0 : ∀ k : ℤ, 0 ≤ k → T.coeffB c k = 0) (hcw : ∀ k : ℤ, ‖T.coeffB c k‖ * σ ^ k ≤ C') :
    gaussNorm (T.coeffB c) ρ ≤ C' * (σ / ρ) := by
  have hρ : 0 < ρ := hσ.trans_le hσρ
  refine gaussNorm_le fun k => ?_
  rcases le_or_gt 0 k with hk | hk
  · rw [hc0 k hk, norm_zero, zero_mul]; positivity
  · have hq : 1 ≤ ρ / σ := by rw [le_div_iff₀ hσ, one_mul]; exact hσρ
    calc ‖T.coeffB c k‖ * ρ ^ k = (‖T.coeffB c k‖ * σ ^ k) * (ρ / σ) ^ k := by
          rw [div_zpow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (zpow_pos hσ k).ne']
      _ ≤ C' * (ρ / σ) ^ (-1 : ℤ) :=
          mul_le_mul (hcw k) (zpow_le_zpow_right₀ hq (by omega)) (zpow_pos (by positivity) k).le hC
      _ = C' * (σ / ρ) := by rw [zpow_neg_one, inv_div]
end GroundTheory.PAdicHodge.TeichLift
