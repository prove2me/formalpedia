-- Prove2me | solution 1 for GlobalTheory.abs_log_norm_det_one_add_sub_re_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:57.184319+00:00
-- url     : https://prove2.me/submissions/a5020075-bfbf-4ef0-9ff7-f7e99bf48dcd

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_17.hex_61.Thm_GlobalTheory_abs_log_norm_multisetProd_sub_le
import Theorems.hex_4c.hex_b1.Thm_GlobalTheory_l2_opNorm_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {M : Matrix n n ℂ} {t : ℝ} (hM : ‖M‖ ≤ t)
    (ht : t < 1) :
    (1 + M).det ≠ 0 ∧ |Real.log ‖(1 + M).det‖ - M.trace.re| ≤
      Fintype.card n * t ^ 2 / (2 * (1 - t)) := by
  have hs : ∀ μ ∈ (1 + M).charpoly.roots, ‖μ - 1‖ ≤ t := by
    intro μ hμ
    have h1 : μ ∈ spectrum ℂ (1 + M) :=
      mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hμ)
    have h2 : μ - 1 ∈ spectrum ℂ M := by
      rw [spectrum.mem_iff] at h1 ⊢
      convert h1 using 2
      rw [map_sub, map_one]
      abel
    have h3 := spectrum.norm_le_norm_mul_of_mem h2
    have h4 := l2_opNorm_one_le (n := n)
    nlinarith [norm_nonneg M]
  have hc : (1 + M).charpoly.roots.card = Fintype.card n := by
    rw [← charpoly_natDegree_eq_dim (1 + M)]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have h := abs_log_norm_multisetProd_sub_le _ ht hs
  rw [← det_eq_prod_roots_charpoly, ← trace_eq_sum_roots_charpoly, hc, trace_add, trace_one,
    add_sub_cancel_left, ← mul_div_assoc] at h
  exact h
end GlobalTheory
