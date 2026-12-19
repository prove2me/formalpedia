-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_curve_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:09:46.258286+00:00
-- url     : https://prove2.me/submissions/0b0803c5-ad16-4639-8387-64330b2c299c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a5.hex_9f.Thm_CarbonPricingTraffic_section_7_affine_strictly_monotone_curve
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧
      (∀ (l₁ l₂ : ℝ), ∀ x₁ ∈ N.WE1 τ g0 l₁, ∀ x₂ ∈ N.WE1 τ g0 l₂,
        m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ (l₂ - l₁) ^ 2 * ∑ ip, g0 ip ^ 2) ∧
      ∃ xf : ℝ → N.Flow, Continuous xf ∧ ∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l := by
  intro τ
  set q : N.Flow → ℝ := fun z => ∑ p, z p * ∑ r, A p r * z r with hq
  -- strong monotonicity of the quadratic form
  have hstrong : ∃ m : ℝ, 0 < m ∧ ∀ z : N.Flow, m * ∑ p, z p ^ 2 ≤ q z := by
    by_cases hne : Nonempty N.Path
    · have hK : IsCompact (Metric.sphere (0 : N.Flow) 1) := isCompact_sphere 0 1
      have hKne : (Metric.sphere (0 : N.Flow) 1).Nonempty := by
        refine ⟨fun _ => 1, ?_⟩
        rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
      have hqc : Continuous q := by rw [hq]; fun_prop
      obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hKne hqc.continuousOn
      have hu0 : u ≠ 0 := by
        intro h; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at hu; exact zero_ne_one hu
      have hm0 : 0 < q u := hA u hu0
      have hcard : (0 : ℝ) < Fintype.card N.Path := by exact_mod_cast Fintype.card_pos
      refine ⟨q u / Fintype.card N.Path, div_pos hm0 hcard, fun z => ?_⟩
      by_cases hz : z = 0
      · subst hz; simp [hq]
      · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
        have hscale : q (‖z‖⁻¹ • z) = ‖z‖⁻¹ ^ 2 * q z := by
          simp only [hq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
        have hmem : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : N.Flow) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
        have h1 : q u ≤ ‖z‖⁻¹ ^ 2 * q z := hscale ▸ hmin hmem
        have h2 : ‖z‖ ^ 2 * q u ≤ q z := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z‖)
          rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hzn.ne', one_pow, one_mul] at this
        have h3 : ∑ p, z p ^ 2 ≤ Fintype.card N.Path * ‖z‖ ^ 2 := by
          have : ∀ p, z p ^ 2 ≤ ‖z‖ ^ 2 := fun p => by
            have := norm_le_pi_norm z p
            rw [Real.norm_eq_abs] at this
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
          calc ∑ p, z p ^ 2 ≤ ∑ _p : N.Path, ‖z‖ ^ 2 := Finset.sum_le_sum fun p _ => this p
            _ = Fintype.card N.Path * ‖z‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc q u / Fintype.card N.Path * ∑ p, z p ^ 2
            ≤ q u / Fintype.card N.Path * (Fintype.card N.Path * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (div_pos hm0 hcard).le
          _ = ‖z‖ ^ 2 * q u := by field_simp
          _ ≤ q z := h2
    · refine ⟨1, one_pos, fun z => ?_⟩
      have : IsEmpty N.Path := not_nonempty_iff.1 hne
      simp [hq]
  obtain ⟨m, hm, hmq⟩ := hstrong
  have hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      m * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x _ y _
    have h := hmq (x - y)
    have e : q (x - y) = ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
      simp only [hq, τ, Pi.sub_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ∑ r, A p r * (x r - y r) = ∑ r, A p r * x r - ∑ r, A p r * y r := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [this]; ring
    simpa only [Pi.sub_apply, e] using h
  have hest : ∀ (l₁ l₂ : ℝ), ∀ x₁ ∈ N.WE1 τ g0 l₁, ∀ x₂ ∈ N.WE1 τ g0 l₂,
      m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ (l₂ - l₁) ^ 2 * ∑ ip, g0 ip ^ 2 := by
    intro l₁ l₂ x₁ hx₁ x₂ hx₂
    have := (lemma_4_1_strongly_monotone_lipschitz N τ m hm hsm (fun _ : Unit => g0)
      (fun _ => l₁) (fun _ => l₂) x₁ x₂ hx₁ hx₂).2
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    calc m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ ip, ((l₂ - l₁) * g0 ip) ^ 2 := this
      _ = (l₂ - l₁) ^ 2 * ∑ ip, g0 ip ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ip _ => by ring
  refine ⟨m, hm, hest, ?_⟩
  obtain ⟨xf, hxf, -⟩ := section_7_affine_strictly_monotone_curve N A b g0 hA
  refine ⟨xf, ?_, hxf⟩
  refine continuous_pi fun p => ?_
  set C : ℝ := (∑ ip, g0 ip ^ 2) / m ^ 2 with hC
  have hC0 : 0 ≤ C := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg m)
  refine LipschitzWith.continuous (K := ⟨Real.sqrt C, Real.sqrt_nonneg _⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun l₁ l₂ => ?_
  rw [Real.dist_eq, Real.dist_eq]
  show |xf l₁ p - xf l₂ p| ≤ Real.sqrt C * |l₁ - l₂|
  have h := hest l₂ l₁ (xf l₂) ((hxf l₂ _).2 rfl) (xf l₁) ((hxf l₁ _).2 rfl)
  have hp : (xf l₁ p - xf l₂ p) ^ 2 ≤ ∑ ip, (xf l₁ ip - xf l₂ ip) ^ 2 :=
    Finset.single_le_sum (f := fun ip => (xf l₁ ip - xf l₂ ip) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  have hsq : (xf l₁ p - xf l₂ p) ^ 2 ≤ C * (l₁ - l₂) ^ 2 := by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc |xf l₁ p - xf l₂ p| = Real.sqrt ((xf l₁ p - xf l₂ p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (C * (l₁ - l₂) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * |l₁ - l₂| := by rw [Real.sqrt_mul hC0, Real.sqrt_sq_eq_abs]
