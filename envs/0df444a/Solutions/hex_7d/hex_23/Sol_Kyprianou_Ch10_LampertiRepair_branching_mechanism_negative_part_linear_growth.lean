-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.branching_mechanism_negative_part_linear_growth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:42:33.388737+00:00
-- url     : https://prove2.me/submissions/ab94562e-75fe-4f87-b88b-0d1f567fe62f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem compensated_exp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x^2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)],?_⟩
  let f : ℝ → ℝ := fun y => y^2/2 - (Real.exp (-y) - 1 + y)
  let d : ℝ → ℝ := fun y => y + Real.exp (-y) - 1
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc 0 x)
    · exact (by dsimp [f]; fun_prop : Continuous f).continuousOn
    · rw [interior_Icc]
      intro y hy
      have h1 := ((hasDerivAt_id y).pow 2).div_const 2
      have h2 := (((hasDerivAt_id y).neg.exp).sub_const 1).add (hasDerivAt_id y)
      have hh := h1.sub h2
      apply hh.hasDerivWithinAt.congr_deriv
      simp [d,Pi.neg_apply]
      ring
    · rw [interior_Icc]
      intro y hy
      dsimp [d]
      linarith [Real.add_one_le_exp (-y)]
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp only [f, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, neg_zero, Real.exp_zero,
    sub_self, add_zero] at h
  linarith

/-- The source jump integrand admits a common second-order Lévy envelope
when the nonnegative Laplace parameter is restricted to a bounded interval. -/
private theorem jumpBound (R θ z : Time) (hθ : θ ≤ R) :
    |Mechanism.jumpIntegrand θ z| ≤ (max 1 ((R : ℝ)^2 / 2)) * min 1 ((z : ℝ)^2) := by
  have hθr : (θ : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr hθ
  have hz0 : 0 ≤ (z : ℝ) := z.coe_nonneg
  have hp : 0 ≤ (θ : ℝ) * (z : ℝ) := mul_nonneg θ.coe_nonneg hz0
  by_cases hz : z < 1
  · have hzr : (z : ℝ) < 1 := by exact_mod_cast hz
    have hzsq : (z : ℝ)^2 ≤ 1 := by nlinarith
    have he := compensated_exp_quadratic ((θ : ℝ) * z) hp
    rw [Mechanism.jumpIntegrand, neg_mul,if_pos hz,abs_of_nonneg he.1,min_eq_right hzsq]
    calc
      Real.exp (-((θ : ℝ) * z)) - 1 + (θ : ℝ) * z ≤ ((θ : ℝ) * z)^2 / 2 := he.2
      _ ≤ ((R : ℝ)^2 / 2) * (z : ℝ)^2 := by
        rw [mul_pow]
        have hsq : (θ : ℝ)^2 ≤ (R : ℝ)^2 := by nlinarith [θ.coe_nonneg, R.coe_nonneg]
        have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (z : ℝ))
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_of_not_gt hz)
    have hzsq : (1 : ℝ) ≤ (z : ℝ)^2 := by nlinarith
    have he : Real.exp (-((θ : ℝ) * z)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    rw [Mechanism.jumpIntegrand, neg_mul,if_neg hz,add_zero,abs_of_nonpos (sub_nonpos.mpr he),
      min_eq_left hzsq,mul_one]
    exact (by linarith [Real.exp_nonneg (-((θ : ℝ) * z))] :
      -(Real.exp (-((θ : ℝ) * z)) - 1) ≤ 1).trans (le_max_left _ _)

private theorem jumpMeasurable (θ : Time) : Measurable (Mechanism.jumpIntegrand θ) := by
  unfold Mechanism.jumpIntegrand
  apply Measurable.add (by fun_prop)
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem baseEnvelope (T : Mechanism.Parameters) :
    Integrable (fun z : Time => min (1 : ℝ) ((z : ℝ)^2)) T.jumps := by
  have hm : Measurable (fun z : Time => min (1 : ℝ) ((z : ℝ)^2)) := by fun_prop
  have hn : 0 ≤ᵐ[T.jumps] (fun z : Time => min (1 : ℝ) ((z : ℝ)^2)) :=
    Eventually.of_forall fun _ => le_min zero_le_one (sq_nonneg _)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
  simpa [ENNReal.ofReal_pow] using T.second_order_integrable.ne

theorem solution (T : Mechanism.Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, -Mechanism.psi T q ≤ C * (1 + (q : ℝ)) := by
  let w (z : Time) := min (1 : ℝ) ((z : ℝ)^2)
  let J := ∫ z : Time, w z ∂T.jumps
  have hw : Integrable w T.jumps := baseEnvelope T
  have hJ : 0 ≤ J := integral_nonneg (fun _ => le_min zero_le_one (sq_nonneg _))
  let C := (T.killing : ℝ) + |T.drift| + J
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q
  have hI : Integrable (Mechanism.jumpIntegrand q) T.jumps :=
    (hw.const_mul (max 1 ((q : ℝ)^2 / 2))).mono' (jumpMeasurable q).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using jumpBound q q z le_rfl)
  have hlo (z : Time) : -w z ≤ Mechanism.jumpIntegrand q z := by
    by_cases hz : z < 1
    · have hNon : 0 ≤ Mechanism.jumpIntegrand q z := by
        simp only [Mechanism.jumpIntegrand,if_pos hz,neg_mul]
        linarith [Real.add_one_le_exp (-((q : ℝ)*(z : ℝ)))]
      exact (neg_nonpos.mpr (le_min zero_le_one (sq_nonneg _))).trans hNon
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
    have hz2 : (1 : ℝ) ≤ (z : ℝ)^2 := by nlinarith
    simp only [w,min_eq_left hz2,Mechanism.jumpIntegrand,if_neg hz,add_zero,neg_mul]
    linarith [Real.exp_nonneg (-((q : ℝ)*(z : ℝ)))]
  have hL : -J ≤ ∫ z, Mechanism.jumpIntegrand q z ∂T.jumps := by
    rw [← integral_neg]
    exact integral_mono_ae hw.neg hI (Eventually.of_forall hlo)
  have hG : 0 ≤ (T.gaussianVariance : ℝ) * (q : ℝ)^2 / 2 := by positivity
  have hD : T.drift * (q : ℝ) ≤ |T.drift| * (q : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) q.coe_nonneg
  have hRest : 0 ≤ ((T.killing : ℝ) + J) * (q : ℝ) := by positivity
  unfold Mechanism.psi
  dsimp [C]
  nlinarith [abs_nonneg T.drift,hD,hG,hL,hRest]
