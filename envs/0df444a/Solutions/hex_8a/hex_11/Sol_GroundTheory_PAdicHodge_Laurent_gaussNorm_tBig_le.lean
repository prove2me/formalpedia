-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_tBig_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:13.675729+00:00
-- url     : https://prove2.me/submissions/dc70ea86-5d32-4d3e-99d3-f8c3da9b0108

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖)
    (hs0 : 0 < s) (hs1 : s < 1) (hs's : s' ≤ s) (hn₀ : q' ≤ s ^ n₀) (hc : ConvergesAt t s)
    (hμ : gaussNorm t s ≤ μ) (hμ1 : μ < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ s') :
    gaussNorm (tBig t) ρ ≤ (s' / s) ^ n₀ := by
  have hs' : 0 < s' := hρ0.trans_le hρ
  refine gaussNorm_le fun n => ?_
  simp only [tBig, trunc, Set.indicator_apply, Set.mem_setOf_eq]
  split_ifs with hn
  · obtain ⟨hn0, hn1⟩ := hn
    have hts : ‖t n‖ * s ^ n < 1 := lt_of_le_of_lt ((hc.le_gaussNorm n).trans hμ) hμ1
    have h1 := hbig _ hn1
    have hsn : s ^ n < q' := by
      have := zpow_pos hs0 n
      nlinarith
    have hnn : (n₀ : ℤ) < n := by
      by_contra hle
      have : s ^ (n₀ : ℤ) ≤ s ^ n :=
        zpow_le_zpow_right_of_le_one₀ hs0 hs1.le (not_lt.1 hle)
      rw [zpow_natCast] at this
      linarith
    have hratio0 : 0 < s' / s := div_pos hs' hs0
    have hratio1 : s' / s ≤ 1 := by rw [div_le_one hs0]; exact hs's
    have e1 : ρ ^ n ≤ s' ^ n := zpow_le_zpow_left₀ hn0 hρ0.le hρ
    have e2 : s' ^ n = s ^ n * (s' / s) ^ n := by
      rw [div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ hs0.ne')]
    have e3 : (s' / s) ^ n ≤ (s' / s) ^ (n₀ : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hratio0 hratio1 hnn.le
    rw [zpow_natCast] at e3
    calc ‖t n‖ * ρ ^ n ≤ ‖t n‖ * s' ^ n := mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ = (‖t n‖ * s ^ n) * (s' / s) ^ n := by rw [e2]; ring
      _ ≤ 1 * (s' / s) ^ n :=
          mul_le_mul_of_nonneg_right hts.le (zpow_pos hratio0 n).le
      _ ≤ (s' / s) ^ n₀ := by rw [one_mul]; exact e3
  · simp only [norm_zero, zero_mul]; positivity
end GroundTheory.PAdicHodge.Laurent
