-- Prove2me | solution 1 for PiNormality.RestrictedComparison.arithmeticAggregate
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:35:10.86283+00:00
-- url     : https://prove2.me/submissions/d159163a-7801-460a-8860-2a82f8014bbf

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_4e.hex_d2.Def_PiBaseB_Approximation_Parameters
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters
import Theorems.hex_1e.hex_f5.Thm_PiNormality_ClearedMinor_cheap_count_of_collision
import Theorems.hex_38.hex_9b.Thm_PiNormality_ClearedMinor_selectedMinor_normalized_lower
import Theorems.hex_00.hex_b8.Thm_PiNormality_RestrictedComparison_tendsto_collisionRate
open OAI.PiExponent

namespace PiNormality.ClearedMinor

/-- The old dimension margin supplies the horizontal size bound. -/
theorem horizontal_of_margin {K : ℕ} {w E ε : ℝ}
    (hw : 0 < w) (hE : 0 ≤ E) (hε : ε ≤ 1 / 2)
    (hmargin : E + 100 * (K : ℝ) / w < ε / 3) : (2 : ℝ) * K ≤ w := by
  have h : 100 * (K : ℝ) / w < 1 := by linarith
  have h' := (div_lt_iff₀ hw).mp h
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  linarith

end PiNormality.ClearedMinor


namespace OAI

namespace PiExponent.Arithmetic

theorem lcmConstant_pos : 0 < lcmConstant := by
  have h : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  dsimp [lcmConstant]
  linarith

end PiExponent.Arithmetic

end OAI


open Filter OAI OAI.PiExponent PiNormality.RestrictedParameters
open scoped Topology

namespace PiNormality.RestrictedComparison

theorem _root_.PiBaseBProof.PiNormality_RestrictedComparison_arithmeticAggregate {b : ℕ} (hb : 2 ≤ b) : ArithmeticAggregateStatement b := by
  classical
  intro ν _ d
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  have hlim : 1 < collisionLimit d := by
    change 1 < collisionConstant * _
    linarith only [d.collision_margin]
  have hrate := (tendsto_collisionRate d).eventually (Ioi_mem_nhds hlim)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcost : 0 ≤ (Arithmetic.lcmConstant * d.F0 * (d.m : ℝ) + 2 * Real.log 2) /
      (d.v0 : ℝ) := div_nonneg (add_nonneg (mul_nonneg
        (mul_nonneg Arithmetic.lcmConstant_pos.le d.F0_pos.le) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) hlog)) d.v0_pos.le
  have hK := ClearedMinor.horizontal_of_margin d.w0_pos hcost d.epsilon_le_half d.dimension_margin
  have hc1 : collisionConstant ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold collisionConstant
    linarith
  let n (i : Fin d.m) : ℕ := (d.q_power i.val).choose
  have hqn (i : Fin d.m) : finiteDenominators d i = b ^ n i := (d.q_power i.val).choose_spec
  have hwm (i : Fin d.m) : d.wstar ≤ MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact d.wstar_lower i
  filter_upwards [hrate, eventually_ge_atTop (d.w0 : ℝ)] with H hr hH
  intro sel hdet
  have hcount := ClearedMinor.cheap_count_of_collision (K := d.K)
    (M := actualRowCount d H) (N := lowIndexCount d H) d.w0_pos hH hK hc1
    d.base.eta_pos.le d.base.eta_lt_one.le
    (le_of_lt (show 1 < collisionRate d H from hr))
  have hlo := ClearedMinor.selectedMinor_normalized_lower
    (finiteNumerators d) b hb n (finiteDenominators d) hqn (finiteDenominators_two_le d)
    d.w0_pos (Nat.zero_lt_of_lt d.K_pos) d.v0_pos d.base.theta_pos (d.w0_pos.trans_le hH)
    d.F0_pos.le d.base.A_pos.le d.wstar_pos hwm hcount sel hdet
  simp_rw [logWeights_eq] at hlo
  change -(1 - (d.base.A : ℝ) * (1 - d.base.eta)) - d.arithmeticError - 0 ≤ _
  unfold actualMinor actualRowCount Data.arithmeticError
  linarith only [hlo]

end PiNormality.RestrictedComparison

theorem solution : type_of% @PiBaseBProof.PiNormality_RestrictedComparison_arithmeticAggregate := @PiBaseBProof.PiNormality_RestrictedComparison_arithmeticAggregate
