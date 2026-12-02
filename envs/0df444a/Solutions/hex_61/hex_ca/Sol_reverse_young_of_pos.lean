-- Prove2me | solution 1 for reverse_young_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:15.149664+00:00
-- url     : https://prove2.me/submissions/7c0e712e-4c7d-4453-aeab-25f1749dea10

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
section
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
section ReverseYoung
private lemma rpow_ge_one_add_mul {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : r ≤ 0) :
    1 + r * (t - 1) ≤ t ^ r := by
  have h_log_le : Real.log t ≤ t - 1 := by
    have h := Real.add_one_le_exp (Real.log t)
    rw [Real.exp_log ht] at h; linarith
  have h_rpow : r * Real.log t + 1 ≤ t ^ r := by
    have h := Real.add_one_le_exp (r * Real.log t)
    have : Real.exp (r * Real.log t) = t ^ r := by
      rw [show r * Real.log t = Real.log t * r from mul_comm _ _]
      exact (Real.rpow_def_of_pos ht r).symm
    linarith
  linarith [mul_le_mul_of_nonpos_left h_log_le hr]
end ReverseYoung
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r s : ℝ} (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1)
    (hrs : 1 / r + 1 / s = 1) :
    a ^ r / r + b ^ s / s ≤ a * b := by
  have hbs_pos : 0 < b ^ (1 - s) := Real.rpow_pos_of_pos hb _
  have ht_pos : 0 < a * b ^ (1 - s) := mul_pos ha hbs_pos
  have hBern := rpow_ge_one_add_mul ht_pos hr.le
  have hexp : (1 - s) * r = -s := by
    have h1r : 1 / r = 1 - 1 / s := by linarith
    have hr0 : r ≠ 0 := ne_of_lt hr
    have hs0' : s ≠ 0 := ne_of_gt hs0
    field_simp at h1r; nlinarith
  have h_tr : (a * b ^ (1 - s)) ^ r = a ^ r * (b ^ s)⁻¹ := by
    calc (a * b ^ (1 - s)) ^ r
        = a ^ r * (b ^ (1 - s)) ^ r := Real.mul_rpow ha.le hbs_pos.le
      _ = a ^ r * b ^ ((1 - s) * r) := by rw [← Real.rpow_mul hb.le]
      _ = a ^ r * b ^ (-s) := by rw [hexp]
      _ = a ^ r * (b ^ s)⁻¹ := by rw [Real.rpow_neg hb.le]
  have hbs_val : 0 < b ^ s := Real.rpow_pos_of_pos hb _
  rw [h_tr] at hBern
  have hBern_mul : (1 + r * (a * b ^ (1 - s) - 1)) * b ^ s ≤ a ^ r := by
    rw [← div_eq_mul_inv] at hBern
    exact (le_div_iff₀ hbs_val).mp hBern
  have hbb : b ^ (1 - s) * b ^ s = b := by
    rw [← Real.rpow_add hb]; ring_nf; exact Real.rpow_one b
  have h_expanded : (1 - r) * b ^ s + r * (a * b) ≤ a ^ r := by
    have : a * b ^ (1 - s) * b ^ s = a * b := by rw [mul_assoc, hbb]
    nlinarith
  have h_1mr_s : (1 - r) * s = -r := by
    have h1r : 1 / r = 1 - 1 / s := by linarith
    have hr0 : r ≠ 0 := ne_of_lt hr
    have hs0' : s ≠ 0 := ne_of_gt hs0
    field_simp at h1r; nlinarith
  have hrs_neg : r * s < 0 := mul_neg_of_neg_of_pos hr hs0
  rw [div_add_div _ _ (ne_of_lt hr) (ne_of_gt hs0), div_le_iff_of_neg hrs_neg]
  nlinarith [h_1mr_s, h_expanded]
