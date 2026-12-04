-- Prove2me | solution 1 for PiNormality.TaylorDenominator.log_product_le
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T09:45:38.896353+00:00
-- url     : https://prove2.me/submissions/29cb2ffe-21c3-41e5-8028-fcc8a2034c29

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_27.hex_50.Thm_PiNormality_TaylorDenominator_log_lcmUpto_le
open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.TaylorDenominator



theorem logConstant_pos : 0 < logConstant := by
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))









end PiNormality.TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator
open PiNormality.TaylorDenominator
theorem solution {ι : Type*} (s : Finset ι) (w : ι → ℝ) (F v H : ℝ)
    (hF : 0 ≤ F) (hv : 0 < v) (hH : 0 ≤ H) (hw : ∀ i ∈ s, 0 < w i) :
    Real.log (∏ i ∈ s, (Nat.lcmUpto (⌈F * w i / v⌉₊ - 1) : ℝ) ^ ⌊H / w i⌋₊) ≤
      H * (logConstant * F * s.card / v) := by
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast Nat.lcmUpto_ne_zero _))]
  simp_rw [Real.log_pow]
  calc
    _ ≤ ∑ i ∈ s, H * (logConstant * F / v) := by
      apply Finset.sum_le_sum
      intro i hi
      let x := F * w i / v
      have hx : 0 ≤ x := div_nonneg (mul_nonneg hF (hw i hi).le) hv.le
      have hpred : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
        by_cases hc : ⌈x⌉₊ = 0
        · simpa [hc] using hx
        · rw [Nat.cast_sub (by omega : 1 ≤ ⌈x⌉₊), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hx]
      have hfac := (log_lcmUpto_le (⌈x⌉₊ - 1)).trans
        (mul_le_mul_of_nonneg_left hpred logConstant_pos.le)
      have hfloor := Nat.floor_le (div_nonneg hH (hw i hi).le)
      calc
        _ ≤ (H / w i) * (logConstant * x) :=
          mul_le_mul hfloor hfac
            (Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos (⌈x⌉₊ - 1)))
            (div_nonneg hH (hw i hi).le)
        _ = _ := by dsimp [x]; field_simp [(hw i hi).ne', hv.ne']
    _ = _ := by simp; ring
