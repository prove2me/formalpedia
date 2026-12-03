-- Prove2me | solution 1 for RelSmoothFOM.PrimalGrad.eq_30
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:30:34.027285+00:00
-- url     : https://prove2.me/submissions/b53076c8-f4fa-4484-8fab-90cee80785b1

/- Convexity helper proofs adapted from carlok, Prove2Me submission
34032d8e-808a-4eca-b75a-19d3ee69d070 (RelSmoothFOM.PrimalGrad.theorem_3_1).
The weighted-sum comparison below proves equation (30) using equation (29)
and the separately proved monotonicity theorem. -/
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Mul
import Definitions.hex_98.hex_62.Def_RelSmoothFOM_PrimalGrad_Setting
import Theorems.hex_1e.hex_28.Thm_RelSmoothFOM_PrimalGrad_eq_29
import Theorems.hex_27.hex_a4.Thm_RelSmoothFOM_PrimalGrad_monotonicity

open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace P2M4960Eq30Aux
open RelSmoothFOM.PrimalGrad
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma grad_of_convexOn {Q : Set E} (g : E → ℝ) (hg : ConvexOn ℝ Q g) {a b : E} (ha : a ∈ Q)
    (hb : b ∈ Q) (hd : DifferentiableAt ℝ g a) :
    g a + fderiv ℝ g a (b - a) ≤ g b := by
  have h1 : HasDerivAt (fun τ : ℝ => a + τ • (b - a)) (b - a) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (b - a)).const_add a
  have h2 : HasFDerivAt g (fderiv ℝ g a) (a + (0:ℝ) • (b - a)) := by
    simpa using hd.hasFDerivAt
  have hderiv := h2.comp_hasDerivAt (0:ℝ) h1
  have tend := hderiv.tendsto_slope_zero_right
  have hle : fderiv ℝ g a (b - a) ≤ g b - g a := by
    refine le_of_tendsto tend ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with τ hτ
    have := hg.2 ha hb (by linarith [hτ.2] : 0 ≤ 1 - τ) hτ.1.le (by ring)
    have e : (1 - τ) • a + τ • b = a + τ • (b - a) := by module
    rw [e] at this
    simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul] at this ⊢
    rw [inv_mul_le_iff₀ hτ.1]
    nlinarith
  linarith

lemma bregman_nonneg (Q : Set E) (h : E → ℝ) (hhd : ∀ x ∈ Q, DifferentiableAt ℝ h x)
    (hhc : ConvexOn ℝ Q h) : ∀ a ∈ Q, ∀ b ∈ Q, 0 ≤ bregman h b a := by
  intro a ha b hb
  have := P2M4960Eq30Aux.grad_of_convexOn h hhc ha hb (hhd a ha)
  simp only [bregman]
  linarith


end P2M4960Eq30Aux

open RelSmoothFOM.PrimalGrad
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQ : Convex ℝ Q)
    (f h : E → ℝ) (hfd : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hfc : ConvexOn ℝ Q f)
    (hhd : ∀ x ∈ Q, DifferentiableAt ℝ h x) (hhc : ConvexOn ℝ Q h)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 ≤ μ) (hμL : μ < L)
    (hsm : IsRelSmooth Q f h L) (hsc : IsRelStronglyConvex Q f h μ)
    (x : ℕ → E) (hrun : IsPrimalGradientRun Q f h L x) :
    ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Q,
      (∑ i ∈ Finset.Icc 1 k, (L / (L - μ)) ^ i) * (f (x k) - f u)
          ≤ L * bregman h u (x 0) - (L / (L - μ)) ^ k * (L * bregman h u (x k)) ∧
      L * bregman h u (x 0) - (L / (L - μ)) ^ k * (L * bregman h u (x k))
          ≤ L * bregman h u (x 0) := by
  intro k hk u hu
  have ha := RelSmoothFOM.PrimalGrad.eq_29 Q hQ f h hfd hfc hhd hhc
    L μ hL hμ hμL hsm hsc x hrun k hk u hu
  have hm : Antitone (fun n : ℕ => f (x n)) :=
    antitone_nat_of_succ_le
      (RelSmoothFOM.PrimalGrad.monotonicity Q hQ f h hfd hfc hhd hhc L hL hsm x hrun)
  have hr : 0 ≤ L / (L - μ) :=
    div_nonneg hL.le (sub_pos.mpr hμL).le
  have hsum :
      (∑ i ∈ Finset.Icc 1 k, (L / (L - μ)) ^ i) * f (x k)
        ≤ ∑ i ∈ Finset.Icc 1 k, (L / (L - μ)) ^ i * f (x i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hm (Finset.mem_Icc.mp hi).2) (pow_nonneg hr i)
  constructor
  · rw [← Finset.sum_mul] at ha
    rw [mul_sub]
    linarith
  · have hxk : x k ∈ Q := by
      cases k with
      | zero => exact hrun.1
      | succ n => exact (hrun.2 n).1
    have hb := P2M4960Eq30Aux.bregman_nonneg Q h hhd hhc (x k) hxk u hu
    exact sub_le_self _ (mul_nonneg (pow_nonneg hr k) (mul_nonneg hL.le hb))
