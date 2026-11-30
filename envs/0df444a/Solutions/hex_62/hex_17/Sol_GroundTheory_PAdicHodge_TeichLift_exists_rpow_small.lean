-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_rpow_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:12:56.153474+00:00
-- url     : https://prove2.me/submissions/ef431362-81d5-4071-8b8c-d2e92c23bb48

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {σ γ C η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ t, 0 < t ∧ t ≤ σ ∧ C * t ^ γ ≤ η := by
  set a : ℝ := η / (C + 1) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨min σ (a ^ γ⁻¹), lt_min hσ (Real.rpow_pos_of_pos ha0 _), min_le_left _ _, ?_⟩
  have ht0 : 0 ≤ min σ (a ^ γ⁻¹) := (lt_min hσ (Real.rpow_pos_of_pos ha0 _)).le
  have h1 : (min σ (a ^ γ⁻¹)) ^ γ ≤ a := by
    calc (min σ (a ^ γ⁻¹)) ^ γ ≤ (a ^ γ⁻¹) ^ γ :=
          Real.rpow_le_rpow ht0 (min_le_right _ _) hγ.le
      _ = a := Real.rpow_inv_rpow ha0.le hγ.ne'
  calc C * (min σ (a ^ γ⁻¹)) ^ γ ≤ C * a := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ (C + 1) * a := by nlinarith
    _ = η := by rw [ha]; field_simp
end GroundTheory.PAdicHodge.TeichLift
