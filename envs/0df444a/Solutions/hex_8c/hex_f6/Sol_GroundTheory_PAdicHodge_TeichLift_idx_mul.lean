-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.idx_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:31.247659+00:00
-- url     : https://prove2.me/submissions/54b74e17-55d3-4ab5-a6a2-3940a68a58d7

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_35.hex_8b.Thm_GroundTheory_PAdicHodge_TeichLift_highIndex_coeffB_mul_of
import Theorems.hex_26.hex_0e.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_mul_sub_lt
import Theorems.hex_75.hex_05.Thm_GroundTheory_PAdicHodge_TeichLift_lowIdx_eq_approx
import Theorems.hex_65.hex_36.Thm_GroundTheory_PAdicHodge_TeichLift_highIdx_eq_approx
import Theorems.hex_0a.hex_bb.Thm_GroundTheory_PAdicHodge_TeichLift_lowIndex_coeffB_mul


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x y : T.RobbaExt ρ0} (hx : x ≠ 0) (hy : y ≠ 0) {ρ : ℝ} (h : 0 < ρ ∧ ρ < ρ0) :
    T.lowIdx (x * y) ρ = T.lowIdx x ρ + T.lowIdx y ρ ∧
      T.highIdx (x * y) ρ = T.highIdx x ρ + T.highIdx y ρ := by
  set c := T.approx hx h
  set e := T.approx hy h
  have hη : 0 < (ρ0 - ρ) / 2 := by linarith [h.2]
  have hηle : ρ + (ρ0 - ρ) / 2 ≤ ρ0 := by linarith [h.2]
  have hmid : ρ + (ρ0 - ρ) / 2 = (ρ + ρ0) / 2 := by ring
  have hce : ∀ σ : Set.Ioc (0 : ℝ) ρ0, ρ ≤ σ → (σ : ℝ) ≤ ρ + (ρ0 - ρ) / 2 →
      T.extNorm ρ0 σ (x * y - ((c * e : T.Econ ρ0) : T.RobbaExt ρ0)) < T.extNorm ρ0 σ (x * y) := by
    intro σ h1 h2
    rw [hmid] at h2
    rw [Completion.coe_mul]
    exact T.extNorm_mul_sub_lt (T.approx_spec hx h σ h1 h2) (T.approx_spec hy h σ h1 h2)
  obtain ⟨hl, hh⟩ := T.idx_eq_of_approx (mul_ne_zero hx hy) h hη hηle hce
  set r : Set.Ioc (0 : ℝ) ρ0 := ⟨ρ, h.1, h.2.le⟩
  have hc0 : (c : T.B) ≠ 0 := T.coe_ne_zero_of_approx (T.approx_spec hx h r le_rfl (mid_rad h).2.2.le)
  have he0 : (e : T.B) ≠ 0 := T.coe_ne_zero_of_approx (T.approx_spec hy h r le_rfl (mid_rad h).2.2.le)
  set r₁ : Set.Ioc (0 : ℝ) ρ0 := ⟨(ρ + ρ0) / 2, (mid_rad h).1, (mid_rad h).2.1⟩
  rw [hl, hh, T.lowIdx_eq_approx hx h, T.lowIdx_eq_approx hy h, T.highIdx_eq_approx hx h,
    T.highIdx_eq_approx hy h]
  refine ⟨T.lowIndex_coeffB_mul h.1 (h.2.trans ρ0.2.2) (T.convergesAt_rad ρ0 c r)
      (T.convergesAt_rad ρ0 e r) hc0 he0, ?_⟩
  exact T.highIndex_coeffB_mul_of h.1 (mid_rad h).2.2 (lt_of_le_of_lt (mid_rad h).2.1 ρ0.2.2)
    (T.convergesAt_rad ρ0 c r) (T.convergesAt_rad ρ0 c r₁) (T.convergesAt_rad ρ0 e r)
    (T.convergesAt_rad ρ0 e r₁) hc0 he0
end GroundTheory.PAdicHodge.TeichLift
