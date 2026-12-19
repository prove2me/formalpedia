-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_multi_price_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:31:01.839359+00:00
-- url     : https://prove2.me/submissions/21268709-11f0-4405-9a19-2c59c55bd104

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_1a.hex_26.Thm_CarbonPricingTraffic_strictly_monotone_matrix_strongly_monotone
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧
      (∀ l₁ l₂ : J → ℝ, ∀ x₁ ∈ N.WE τ (Inst.constExt g0) l₁, ∀ x₂ ∈ N.WE τ (Inst.constExt g0) l₂,
        m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) ^ 2) ∧
      ∃ xf : (J → ℝ) → N.Flow, Continuous xf ∧
        ∀ (l : J → ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g0) l ↔ y = xf l := by
  intro τ
  obtain ⟨m, hm, hmq⟩ := strictly_monotone_matrix_strongly_monotone A hA
  have hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      m * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x _ y _
    have h := hmq (x - y)
    have e : ∑ p, (x - y) p * ∑ q, A p q * (x - y) q =
        ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
      simp only [τ, Pi.sub_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ∑ r, A p r * (x r - y r) = ∑ r, A p r * x r - ∑ r, A p r * y r := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [this]; ring
    rw [e] at h
    simpa only [Pi.sub_apply] using h
  have hest : ∀ l₁ l₂ : J → ℝ, ∀ x₁ ∈ N.WE τ (Inst.constExt g0) l₁,
      ∀ x₂ ∈ N.WE τ (Inst.constExt g0) l₂,
      m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) ^ 2 :=
    fun l₁ l₂ x₁ hx₁ x₂ hx₂ =>
      (lemma_4_1_strongly_monotone_lipschitz N τ m hm hsm g0 l₁ l₂ x₁ x₂ hx₁ hx₂).2
  refine ⟨m, hm, hest, ?_⟩
  -- existence
  have hex : ∀ l : J → ℝ, ∃ x, x ∈ N.WE τ (Inst.constExt g0) l := by
    intro l
    have hcont : Continuous (Inst.pricedCost τ (Inst.constExt g0) l) := by
      have : Inst.pricedCost τ (Inst.constExt g0) l =
          fun x ip => ∑ q, A ip q * x q + b ip + ∑ j, l j * g0 j ip := by
        funext x ip; simp only [Inst.pricedCost, Inst.constExt]; rfl
      rw [this]; fun_prop
    obtain ⟨x, -, -, hw⟩ := lemma_3_1_wardrop_existence N _ hcont.continuousOn
    exact ⟨x, hw⟩
  -- uniqueness, from the estimate with equal prices
  have huniq : ∀ l : J → ℝ, ∀ y ∈ N.WE τ (Inst.constExt g0) l,
      ∀ z ∈ N.WE τ (Inst.constExt g0) l, y = z := by
    intro l y hy z hz
    have h := hest l l y hy z hz
    simp only [sub_self, zero_mul, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h
    have hsum : ∑ ip, (z ip - y ip) ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ ip, (z ip - y ip) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm2 : 0 < m ^ 2 := by positivity
      nlinarith
    funext ip
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ip _ => sq_nonneg (z ip - y ip))).1 hsum ip
      (Finset.mem_univ ip)
    have : z ip - y ip = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  choose xf hxf using hex
  refine ⟨xf, ?_, fun l y => ⟨fun hy => huniq l y hy (xf l) (hxf l), fun h => h ▸ hxf l⟩⟩
  -- continuity: each coordinate is Lipschitz for the sup norm on prices
  set C' : ℝ := ∑ ip, (∑ j, |g0 j ip|) ^ 2 with hC'
  set C : ℝ := C' / m ^ 2 with hC
  have hC0 : 0 ≤ C := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg m)
  have hR : ∀ (a c : J → ℝ) (ip : N.Path),
      (∑ j, (a j - c j) * g0 j ip) ^ 2 ≤ ‖a - c‖ ^ 2 * (∑ j, |g0 j ip|) ^ 2 := by
    intro a c ip
    have h1 : |∑ j, (a j - c j) * g0 j ip| ≤ ‖a - c‖ * ∑ j, |g0 j ip| := by
      calc |∑ j, (a j - c j) * g0 j ip| ≤ ∑ j, |(a j - c j) * g0 j ip| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |a j - c j| * |g0 j ip| := by simp only [abs_mul]
        _ ≤ ∑ j, ‖a - c‖ * |g0 j ip| := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have := norm_le_pi_norm (a - c) j
            rwa [Real.norm_eq_abs, Pi.sub_apply] at this
        _ = ‖a - c‖ * ∑ j, |g0 j ip| := by rw [Finset.mul_sum]
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine continuous_pi fun p => ?_
  refine LipschitzWith.continuous (K := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun a c => ?_
  rw [Real.dist_eq, dist_eq_norm]
  show |xf a p - xf c p| ≤ Real.sqrt C * ‖a - c‖
  have h := hest c a (xf c) (hxf c) (xf a) (hxf a)
  have hp : (xf a p - xf c p) ^ 2 ≤ ∑ ip, (xf a ip - xf c ip) ^ 2 :=
    Finset.single_le_sum (f := fun ip => (xf a ip - xf c ip) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  have hRs : ∑ ip, (∑ j, (a j - c j) * g0 j ip) ^ 2 ≤ ‖a - c‖ ^ 2 * C' := by
    rw [hC', Finset.mul_sum]
    exact Finset.sum_le_sum fun ip _ => hR a c ip
  have hsq : (xf a p - xf c p) ^ 2 ≤ C * ‖a - c‖ ^ 2 := by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc |xf a p - xf c p| = Real.sqrt ((xf a p - xf c p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (C * ‖a - c‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * ‖a - c‖ := by
      rw [Real.sqrt_mul hC0, Real.sqrt_sq (norm_nonneg _)]
