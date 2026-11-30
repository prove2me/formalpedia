-- Prove2me | solution 1 for SYK.CLT.Setting.logLinearError_le_sq_of_half_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:06.749477+00:00
-- url     : https://prove2.me/submissions/454ea984-993a-4663-93ad-ea032152ecb6

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Theorems.hex_9b.hex_d5.Thm_SYK_CLT_Setting_Y_pos

section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SYK.CLT
private theorem log_linear_error_le_sq {y : ℝ}
    (hy : 0 < y) (hhalf : (1 / 2 : ℝ) ≤ y) :
    y - 1 - Real.log y ≤ 2 * (y - 1) ^ 2 := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at hlog
  have h1 : y - 1 - Real.log y ≤ (y - 1) ^ 2 / y := by
    apply (le_div_iff₀ hy).2
    have h := mul_le_mul_of_nonneg_left hlog hy.le
    field_simp at h
    nlinarith
  have h2 : (y - 1) ^ 2 / y ≤ 2 * (y - 1) ^ 2 := by
    apply (div_le_iff₀ hy).2
    nlinarith [sq_nonneg (y - 1)]
  exact h1.trans h2
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q)
    (hhalf : (1 / 2 : ℝ) ≤ S.Y β n g) :
    S.logLinearError β n g ≤ 2 * (S.Y β n g - 1) ^ 2 :=
  log_linear_error_le_sq (S.Y_pos β n g) hhalf
end Setting
end SYK.CLT
