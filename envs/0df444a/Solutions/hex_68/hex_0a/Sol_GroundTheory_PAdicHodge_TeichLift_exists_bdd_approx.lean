-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_bdd_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:45.421452+00:00
-- url     : https://prove2.me/submissions/f6d1a3ff-4deb-42bb-8332-bb63ca0060ff

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) (σ : Set.Ioc (0 : ℝ) ρ0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (U : Γ) (hU : T.IsBddElt U), ∀ ρ : Set.Ioc (0 : ℝ) ρ0, (σ : ℝ) ≤ ρ →
      T.extNorm ρ0 ρ (x - ((⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0)) < ε := by
  have hO : {y : T.RobbaExt ρ0 | T.extNorm ρ0 σ (x - y) < ε / 2 ∧
      T.extNorm ρ0 (topRad ρ0) (x - y) < ε / 2} ∈ 𝓝 x := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt ((T.continuous_extNorm _).comp (continuous_const.sub continuous_id))
        continuous_const).inter (isOpen_lt ((T.continuous_extNorm _).comp
          (continuous_const.sub continuous_id)) continuous_const)
    · simp only [Set.mem_setOf_eq, sub_self, extNorm_zero]; exact ⟨by linarith, by linarith⟩
  obtain ⟨b, hb1, hb2⟩ := Completion.denseRange_coe.mem_nhds hO
  have hbρ : ∀ ρ : Set.Ioc (0 : ℝ) ρ0, (σ : ℝ) ≤ ρ → T.extNorm ρ0 ρ (x - b) < ε / 2 := fun ρ h =>
    (T.extNorm_le_max σ (topRad ρ0) ρ h ρ.2.2 _).trans_lt (max_lt hb1 hb2)
  obtain ⟨N, X, hX⟩ := IsLocalization.Away.surj T.π (b : T.B)
  have hXc : ConvergesAt (T.zcoeff X) ρ0 := by
    have := b.2
    rwa [mem_Econ, T.coeffB_eq hX, convergesAt_shift_iff ρ0.2.1] at this
  have hσ0 : 0 < (σ : ℝ) := σ.2.1
  obtain ⟨M, hM⟩ : ∃ M, gaussNorm (T.zcoeff (X - T.partialSum X M)) ρ0 < ε / 2 * (σ : ℝ) ^ N :=
    ((T.tendsto_gaussNorm_sub_partialSum ρ0.2.1 hXc).eventually
      (gt_mem_nhds (by positivity))).exists
  refine ⟨N, T.partialSum X M, T.isBddElt_partialSum X M, fun ρ hρ => ?_⟩
  have hρ0 : 0 < (ρ : ℝ) := ρ.2.1
  set c : T.Econ ρ0 := ⟨T.bddB (T.partialSum X M) N, T.bddB_mem_Econ (T.isBddElt_partialSum X M) N ρ0⟩
  have h2 : T.extNorm ρ0 ρ ((b : T.RobbaExt ρ0) - c) < ε / 2 := by
    rw [← Completion.coe_sub, extNorm_coe]
    have hd : ((b - c : T.Econ ρ0) : T.B) * algebraMap Γ T.B T.π ^ N =
        algebraMap Γ T.B (X - T.partialSum X M) := by
      rw [show ((b - c : T.Econ ρ0) : T.B) = (b : T.B) - T.bddB (T.partialSum X M) N from rfl,
        sub_mul, hX, T.bddB_mul_pow, map_sub]
    rw [T.coeffB_eq hd, gaussNorm_shift hρ0]
    have hmono := T.gaussNorm_mono (x := X - T.partialSum X M) hρ0 ρ.2.2
      (T.convergesAt_sub_partialSum ρ0.2.1 hXc M)
    have hρN : (ρ : ℝ) ^ (-(N : ℤ)) ≤ (σ : ℝ) ^ (-(N : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hσ0 N) (pow_le_pow_left₀ hσ0.le hρ N)
    calc gaussNorm (T.zcoeff (X - T.partialSum X M)) ρ * (ρ : ℝ) ^ (-(N : ℤ))
        ≤ gaussNorm (T.zcoeff (X - T.partialSum X M)) ρ0 * (σ : ℝ) ^ (-(N : ℤ)) :=
          mul_le_mul hmono hρN (zpow_pos hρ0 _).le (gaussNorm_nonneg ρ0.2.1)
      _ < ε / 2 * (σ : ℝ) ^ N * (σ : ℝ) ^ (-(N : ℤ)) :=
          mul_lt_mul_of_pos_right hM (zpow_pos hσ0 _)
      _ = ε / 2 := by
          rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hσ0.ne', add_neg_cancel, zpow_zero, mul_one]
  have e : x - (c : T.RobbaExt ρ0) = (x - b) + ((b : T.RobbaExt ρ0) - c) := by ring
  rw [e]
  exact (T.extNorm_add_le _ _ _).trans_lt (max_lt ((hbρ ρ hρ).trans (half_lt_self hε))
    (h2.trans (half_lt_self hε)))
end GroundTheory.PAdicHodge.TeichLift
