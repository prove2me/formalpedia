-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.chiSquare_norm_tails
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:16:33.334319+00:00
-- url     : https://prove2.me/submissions/37f81be3-963a-42c3-85b6-562219dc710c

import Definitions.hex_7c.hex_4d.Def_QAlgorithms_Papers_Independent_Intake100_P61
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped ENNReal Topology
namespace ChiProof
abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
def energy {n : ℕ} (z : Fin n → ℝ) := ∑ i, (z i)^2
lemma oneSquare (t : ℝ) (ht : 0 < 1 - 2*t) :
    (∫ z : ℝ, exp (t*z^2) ∂gaussianReal 0 1) = exp (-log (1-2*t)/2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have eq (z : ℝ) : gaussianPDFReal 0 1 z • exp (t*z^2) =
      (√(2*π))⁻¹ * exp (-((1-2*t)/2)*z^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,exp_half,exp_neg,exp_log ht]
  rw [show π / ((1 - 2*t)/2) = (2*π)*(1-2*t)⁻¹ by field_simp,
    Real.sqrt_mul (show 0 ≤ 2*π by positivity),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
lemma squares (n : ℕ) (t : ℝ) (ht : 0 < 1-2*t) :
    (∫ z, exp (t * energy z) ∂law n) = exp ((n:ℝ)*(-log (1-2*t)/2)) := by
  simp only [energy,Finset.mul_sum,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun z : ℝ => exp (t*z^2))]
  simp [oneSquare t ht,Real.exp_nat_mul]
lemma tail (n : ℕ) (s : Set (Fin n → ℝ)) (t x : ℝ) (ht : 0 < 1-2*t)
    (hs : ∀ z ∈ s, (n:ℝ)*(-log (1-2*t)/2) + x ≤ t * energy z) :
    law n s ≤ ENNReal.ofReal (exp (-x)) := by
  let a := (n:ℝ)*(-log (1-2*t)/2)
  let f := fun z : Fin n → ℝ => exp (t * energy z)
  have hi : Integrable f (law n) := by
    by_contra h
    exact (exp_pos a).ne' ((squares n t ht).symm.trans (integral_undef h))
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (law n) fun z => (exp_pos (t * energy z)).le) hi (exp (a+x))
  rw [squares n t ht] at h
  refine (measure_mono (show s ⊆ {z | exp (a+x) ≤ f z} from fun z hz => exp_le_exp.mpr (hs z hz))).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law n) {z | exp (a+x) ≤ f z})]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (exp_pos (a+x))
  rw [← Real.exp_add,add_neg_cancel_right]
  exact h

lemma plus (u : ℝ) (hu : 0 < u) :
    let v := 1+2*u+2*u^2
    let t := (1-v⁻¹)/2
    0 < t ∧ 0 < 1-2*t ∧ -log (1-2*t)/2 + u^2 ≤ t*v := by
  intro v t
  have hv : 1 < v := by unfold v; nlinarith
  have h0 := zero_lt_one.trans hv
  have eq : 1-2*t = v⁻¹ := by unfold t; ring
  have l : log v ≤ 2*u := by
    rw [Real.log_le_iff_le_exp h0]
    exact le_trans (by unfold v; linarith) (Real.quadratic_le_exp_of_nonneg (by positivity))
  rw [eq,log_inv,neg_neg]
  refine ⟨div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hv)) (by norm_num),by positivity,?_⟩
  have h : t*v = (v-1)/2 := by unfold t; field_simp
  rw [h]
  unfold v at *
  linarith
lemma minus (u : ℝ) (hu : 0 < u) :
    -log (1-2*(-u))/2 + u^2 ≤ (-u)*(1-2*u) := by
  have l := Real.le_log_one_add_of_nonneg (show 0 ≤ 2*u by positivity)
  have h : 2*u-2*u^2 ≤ 2*(2*u)/(2*u+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ u^3 by positivity]
  rw [mul_neg,sub_neg_eq_add]
  linarith
end ChiProof
open ChiProof

theorem solution
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    let law : Measure (Fin n → ℝ) :=
      Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    law {z | (∑ i : Fin n, (z i) ^ 2) - (n : ℝ) ≥
      2 * Real.sqrt ((n : ℝ) * x) + 2 * x} ≤ ENNReal.ofReal (Real.exp (-x)) ∧
    law {z | (n : ℝ) - (∑ i : Fin n, (z i) ^ 2) ≥
      2 * Real.sqrt ((n : ℝ) * x)} ≤ ENNReal.ofReal (Real.exp (-x)) := by
  let u := √(x / (n:ℝ))
  have hu : 0 < u := by unfold u; positivity
  have u2 : (n:ℝ)*u^2 = x := by
    unfold u
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have un : (n:ℝ)*u = √((n:ℝ)*x) := by
    rw [← Real.sqrt_sq (show 0 ≤ (n:ℝ)*u by positivity),mul_pow,← u2]
    congr 1
    ring
  have hn' : (0:ℝ) < n := by positivity
  constructor
  · let v := 1+2*u+2*u^2
    let t := (1-v⁻¹)/2
    obtain ⟨ht,h0,hb⟩ := plus u hu
    change 0 < t at ht
    refine tail n _ t x h0 ?_
    intro z hz
    change 2 * √((n:ℝ)*x) + 2*x ≤ energy z - n at hz
    have h : (n:ℝ)*v ≤ energy z := by unfold v; linarith
    have hb' : -log (1-2*t)/2 + u^2 ≤ t*v := hb
    linarith only [u2,mul_le_mul_of_nonneg_left hb' hn'.le,mul_le_mul_of_nonneg_left h ht.le]
  · refine tail n _ (-u) x (by linarith) ?_
    intro z hz
    change 2 * √((n:ℝ)*x) ≤ (n:ℝ) - energy z at hz
    have h : energy z ≤ (n:ℝ)*(1-2*u) := by linarith
    linarith only [u2,mul_le_mul_of_nonneg_left (ChiProof.minus u hu) hn'.le,
      mul_le_mul_of_nonneg_left h hu.le]

end
