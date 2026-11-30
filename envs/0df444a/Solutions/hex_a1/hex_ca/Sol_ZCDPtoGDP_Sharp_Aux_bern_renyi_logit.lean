-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.bern_renyi_logit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:46.946113+00:00
-- url     : https://prove2.me/submissions/a292aa2b-0337-40ee-8855-8d47395134b4

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_BERN2
open ZCDPtoGDP.Sharp

noncomputable def B (s : ℝ) : ℝ := Real.log (1 + Real.exp (-s))

lemma one_add_pos (s : ℝ) : 0 < 1 + Real.exp (-s) := by positivity

lemma sig_eq (s : ℝ) : Real.sigmoid s = Real.exp (-B s) := by
  rw [Real.exp_neg, B, Real.exp_log (one_add_pos s)]; rfl

lemma B_neg (s : ℝ) : B (-s) = s + B s := by
  unfold B
  have : 1 + Real.exp (-(-s)) = Real.exp s * (1 + Real.exp (-s)) := by
    rw [neg_neg, mul_add, mul_one, ← Real.exp_add]; simp [add_comm]
  rw [this, Real.log_mul (Real.exp_pos s).ne' (one_add_pos s).ne', Real.log_exp]

lemma one_sub_sig (s : ℝ) : 1 - Real.sigmoid s = Real.exp (-(s + B s)) := by
  rw [← Real.sigmoid_neg, sig_eq, B_neg]

lemma h_eq (s : ℝ) : hFun s = s / 2 + B s - Real.log 2 := by
  unfold hFun B
  have : Real.cosh (s / 2) = Real.exp (s / 2) * (1 + Real.exp (-s)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show s / 2 + -s = -(s / 2) by ring]
  rw [this, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' (one_add_pos s).ne', Real.log_exp]

lemma real_identity (u v η : ℝ) :
    Real.log (Real.sigmoid u ^ η * Real.sigmoid v ^ (1 - η) +
      (1 - Real.sigmoid u) ^ η * (1 - Real.sigmoid v) ^ (1 - η)) =
      hFun (η * u + (1 - η) * v) - η * hFun u - (1 - η) * hFun v := by
  rw [one_sub_sig, one_sub_sig, sig_eq, sig_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_mul]
  have hS : Real.exp (-B u * η) * Real.exp (-B v * (1 - η)) +
      Real.exp (-(u + B u) * η) * Real.exp (-(v + B v) * (1 - η)) =
      Real.exp (-B u * η - B v * (1 - η)) * (1 + Real.exp (-(η * u + (1 - η) * v))) := by
    rw [mul_add, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  rw [hS, Real.log_mul (Real.exp_pos _).ne' (one_add_pos _).ne', Real.log_exp]
  rw [h_eq, h_eq, h_eq]
  change _ + B (η * u + (1 - η) * v) = _
  ring

end ZG_BERN2

open ZCDPtoGDP.Sharp in
theorem solution (u v η : ℝ) (hη : 1 < η) :
    renyiDiv η (bern (Real.sigmoid u)) (bern (Real.sigmoid v)) =
      (((hFun (η * u + (1 - η) * v) - η * hFun u - (1 - η) * hFun v) / (η - 1) : ℝ) : EReal) := by
  have hu := Real.sigmoid_pos u
  have hv := Real.sigmoid_pos v
  have hu1 : 0 < 1 - Real.sigmoid u := by linarith [Real.sigmoid_lt_one u]
  have hv1 : 0 < 1 - Real.sigmoid v := by linarith [Real.sigmoid_lt_one v]
  rw [(ZCDPtoGDP.Sharp.Aux.bern_renyi _ _ η hu.le (Real.sigmoid_le_one u) hv.le
    (Real.sigmoid_le_one v) hη).2]
  rw [ENNReal.ofReal_rpow_of_pos hu, ENNReal.ofReal_rpow_of_pos hv, ENNReal.ofReal_rpow_of_pos hu1,
    ENNReal.ofReal_rpow_of_pos hv1, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.log_ofReal_of_pos (by positivity), ZG_BERN2.real_identity, ← EReal.coe_mul]
  congr 1
  rw [div_eq_inv_mul]
