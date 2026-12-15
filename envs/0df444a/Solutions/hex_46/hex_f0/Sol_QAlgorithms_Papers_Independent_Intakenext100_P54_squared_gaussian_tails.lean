-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.squared_gaussian_tails
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:38.527979+00:00
-- url     : https://prove2.me/submissions/d6a6e39c-3ab3-43d8-b94e-c9cb24216b03

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianEnergy
/-- Log-MGF of a Gaussian square normalized by twice its variance. -/
theorem halfSquare_mgf (v : ℝ≥0) (hv : 0 < v) (t : ℝ) (ht : t < 1) :
    (∫ x : ℝ, exp (t * (x^2 / (2*v))) ∂gaussianReal 0 v) = exp (-log (1-t)/2) := by
  have h : (0:ℝ) < v := hv
  have h' : 0 < 1-t := by linarith
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp only [gaussianPDFReal, sub_zero, smul_eq_mul, mul_assoc, ← exp_add]
  simp_rw [show ∀ x : ℝ, -x^2 / (2*v) + t * (x^2/(2*v)) = -((1-t)/(2*v))*x^2 by intro x; ring]
  rw [integral_const_mul, integral_gaussian,
      show π / ((1-t)/(2*v)) = (2*π*v)/(1-t) by field_simp,
      sqrt_div (by positivity)]
  rw [show -log (1-t)/2 = -log (sqrt (1-t)) by rw [log_sqrt h'.le]; ring, exp_neg, exp_log (sqrt_pos.mpr h')]
  field_simp
end GaussianEnergy

theorem solution {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (N : ℕ) (hN : 0 < N)
    (s2 : ℝ≥0) (hs : 0 < s2) (Y : Fin N → Omega → ℝ)
    (hMeas : ∀ i, Measurable (Y i)) (hInd : iIndepFun Y mu)
    (hLaw : ∀ i, Measure.map (Y i) mu = gaussianReal 0 s2)
    (eps : ℝ) (heps : 0 ≤ eps) :
    mu {w | (∑ i, Y i w ^ 2) / (N : ℝ) > (1 + eps) * s2} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (eps - Real.log (1 + eps)) / (2 * Real.log 2))) ∧
    (eps < 1 → mu {w | (∑ i, Y i w ^ 2) / (N : ℝ) < (1 - eps) * s2} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * (-eps - Real.log (1 - eps)) / (2 * Real.log 2)))) ∧
    (1 ≤ eps → mu {w | (∑ i, Y i w ^ 2) / (N : ℝ) < (1 - eps) * s2} = 0) := by
  let X (i : Fin N) (w : Omega) := Y i w ^ 2 / (2*s2)
  let S := ∑ i, X i
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hv : (0:ℝ) < s2 := hs
  have hm (i) : Measurable (X i) := ((hMeas i).pow_const 2).div_const _
  have hind : iIndepFun X mu := hInd.comp (fun _ x => x^2/(2*(s2:ℝ))) (fun _ => by fun_prop)
  have mg (i) (t : ℝ) (ht : t < 1) : mgf (X i) mu t = exp (-log (1-t)/2) := by
    have hl : HasLaw (Y i) (gaussianReal 0 s2) mu := ⟨(hMeas i).aemeasurable, hLaw i⟩
    exact (hl.integral_comp (f := fun x => exp (t * (x^2/(2*s2)))) (by fun_prop)).trans
      (GaussianEnergy.halfSquare_mgf s2 hs t ht)
  have hi (t : ℝ) (ht : t < 1) : Integrable (fun w => exp (t * S w)) mu := by
    apply hind.integrable_exp_mul_sum hm
    intro i _
    by_contra h
    have hz : mgf (X i) mu t = 0 := integral_undef h
    rw [mg i t ht] at hz
    exact (exp_ne_zero _) hz
  have eval (b : ℝ) (hb : 0 < b) :
      exp (-(1-b⁻¹)*((N:ℝ)*b/2)) * mgf S mu (1-b⁻¹) =
      (2:ℝ)^(-(N:ℝ)*(b-1-log b)/(2*log 2)) := by
    have ht : 1-b⁻¹ < 1 := by linarith [inv_pos.mpr hb]
    rw [show mgf S mu _ = _ from hind.mgf_sum hm Finset.univ]
    simp only [mg _ _ ht, sub_sub_cancel, log_inv, neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← exp_nat_mul, ← exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    field_simp [hb.ne', (log_pos (by norm_num : (1:ℝ)<2)).ne']
    <;> ring
  have hscale (w) : S w = (∑ i, Y i w ^ 2) / (2*s2) := by
    simp [S, X, Finset.sum_apply, Finset.sum_div]
  have hu (b : ℝ) (hb : 1 ≤ b) :
      mu {w | (∑ i, Y i w^2)/(N:ℝ) > b*s2} ≤ ENNReal.ofReal ((2:ℝ)^(-(N:ℝ)*(b-1-log b)/(2*log 2))) := by
    have hp : 0 < b := by linarith
    have ht : 1-b⁻¹ < 1 := by linarith [inv_pos.mpr hp]
    have h := measure_ge_le_exp_mul_mgf ((N:ℝ)*b/2) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hb)) (hi _ ht)
    rw [← ofReal_measureReal (μ := mu)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_mono ?_).trans (h.trans_eq (eval b hp))
    intro w hw
    change _ ≤ S w
    rw [hscale, le_div_iff₀ (by positivity : 0 < 2*(s2:ℝ))]
    exact le_of_lt (by convert (lt_div_iff₀ hn).mp hw using 1 <;> ring)
  have hl (b : ℝ) (hp : 0 < b) (hb : b ≤ 1) :
      mu {w | (∑ i, Y i w^2)/(N:ℝ) < b*s2} ≤ ENNReal.ofReal ((2:ℝ)^(-(N:ℝ)*(b-1-log b)/(2*log 2))) := by
    have ht : 1-b⁻¹ < 1 := by linarith [inv_pos.mpr hp]
    have h := measure_le_le_exp_mul_mgf ((N:ℝ)*b/2) (sub_nonpos.mpr ((le_inv_comm₀ zero_lt_one hp).mpr (by simpa using hb))) (hi _ ht)
    rw [← ofReal_measureReal (μ := mu)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_mono ?_).trans (h.trans_eq (eval b hp))
    intro w hw
    change S w ≤ _
    rw [hscale, div_le_iff₀ (by positivity : 0 < 2*(s2:ℝ))]
    exact le_of_lt (by convert (div_lt_iff₀ hn).mp hw using 1 <;> ring)
  refine ⟨by simpa using hu (1+eps) (by linarith), ?_, ?_⟩
  · intro he
    simpa only [show 1-eps-1 = -eps by ring] using hl (1-eps) (by linarith) (by linarith)
  · intro he
    suffices {w | (∑ i, Y i w^2)/(N:ℝ) < (1-eps)*s2} = ∅ by rw [this, measure_empty]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w
    exact not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.le).trans (by positivity))
