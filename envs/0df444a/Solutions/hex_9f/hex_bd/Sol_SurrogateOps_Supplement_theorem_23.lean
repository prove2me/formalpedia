-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_23
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:41:14.723504+00:00
-- url     : https://prove2.me/submissions/d941eebb-e3e7-426b-8a18-6f6796c1218a

import Mathlib
import Definitions.hex_54.hex_6d.Def_SurrogateOps_GradAccAt

namespace SurrogateOps.Supplement

/-- **Theorem 23 (Gradient accuracy at `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate
Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 23, p.14 (standing
assumptions of §4, p.12).
For `F = f₁/f₂`, `F̃_Δ = f̃_{1,Δ}/f̃_{2,Δ}`, models exact at `x0` and `N^g_F = min{N^g_1, N^g_2}`:
`‖∇F(x0) - ∇F̃_Δ(x0)‖ ≤ K Δ^{N^g_F}` with
`K = |1/f₂(x0)| κ^g_1 Δ̄^{N^g_1 - N^g_F} + |f₁(x0)/f₂²(x0)| κ^g_2 Δ̄^{N^g_2 - N^g_F}`, and `{F̃_Δ}`
provides order-`N^g_F` gradient accuracy of `F` at `x0`.

**Formalization Note.** Order-∞ function accuracy at `x0` with constant `0` is the equality
`fm Δ x0 = f x0` (p.6). `hne` is the standing assumption of §4. `∇f̃_{i,Δ}(x0)` must exist; `hm₁`,
`hm₂` state that. -/
theorem theorem_23_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Ng₁ Ng₂ κg₁ κg₂ NF K : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hne : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, f₂ x ≠ 0 ∧ fm₂ Δ x ≠ 0)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, DifferentiableAt ℝ (fm₁ Δ) x0)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, DifferentiableAt ℝ (fm₂ Δ) x0)
    (he₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₁ Δ x0 = f₁ x0)
    (he₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₂ Δ x0 = f₂ x0)
    (hg₁ : GradAccAt f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hg₂ : GradAccAt f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hNF : NF = min Ng₁ Ng₂)
    (hK : K = |1 / f₂ x0| * κg₁ * Δbar ^ (Ng₁ - NF) + |f₁ x0 / f₂ x0 ^ 2| * κg₂ * Δbar ^ (Ng₂ - NF)) :
    (∀ Δ ∈ Set.Ioc 0 Δbar,
      ‖fderiv ℝ (fun x => f₁ x / f₂ x) x0 - fderiv ℝ (fun x => fm₁ Δ x / fm₂ Δ x) x0‖
        ≤ K * Δ ^ NF) ∧
    ∃ κ, GradAccAt (fun x => f₁ x / f₂ x) (fun Δ x => fm₁ Δ x / fm₂ Δ x) x0 Δbar NF κ := by
      have hdiv : ∀ (c e : EuclideanSpace ℝ (Fin d) → ℝ) (c' e' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          HasFDerivAt c c' x0 → HasFDerivAt e e' x0 → e x0 ≠ 0 →
          HasFDerivAt (fun x => c x / e x) ((e x0)⁻¹ • c' - (c x0 / e x0 ^ 2) • e') x0 := by
        intro c e c' e' hc he hx
        have hinv : HasFDerivAt (fun x => (e x)⁻¹) ((-(e x0 ^ 2)⁻¹) • e') x0 :=
          (hasDerivAt_inv hx).comp_hasFDerivAt x0 he
        have h3 : HasFDerivAt (fun x => c x * (e x)⁻¹) (c x0 • (-(e x0 ^ 2)⁻¹ • e') + (e x0)⁻¹ • c') x0 :=
          hc.mul hinv
        simp only [div_eq_mul_inv]
        refine h3.congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      have hΔmem : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
      have h2 : f₂ x0 ≠ 0 := (hne Δbar hΔmem x0 (Metric.mem_closedBall_self hΔbar.le)).1
      have hd1 := (hf₁.differentiable one_ne_zero x0).hasFDerivAt
      have hd2 := (hf₂.differentiable one_ne_zero x0).hasFDerivAt
      obtain ⟨hN1, hk1, hb1⟩ := hg₁
      obtain ⟨hN2, hk2, hb2⟩ := hg₂
      have hNF0 : 0 ≤ NF := by rw [hNF]; exact le_min hN1 hN2
      have hK0 : 0 ≤ K := by
        rw [hK]
        have := Real.rpow_nonneg hΔbar.le (Ng₁ - NF)
        have := Real.rpow_nonneg hΔbar.le (Ng₂ - NF)
        positivity
      have main : ∀ Δ ∈ Set.Ioc 0 Δbar,
          ‖fderiv ℝ (fun x => f₁ x / f₂ x) x0 - fderiv ℝ (fun x => fm₁ Δ x / fm₂ Δ x) x0‖
            ≤ K * Δ ^ NF := by
        intro Δ hΔ
        have hm1 := (hm₁ Δ hΔ).hasFDerivAt
        have hm2 := (hm₂ Δ hΔ).hasFDerivAt
        have hF := (hdiv _ _ _ _ hd1 hd2 h2).fderiv
        have hG := (hdiv _ _ _ _ hm1 hm2 (by rw [he₂ Δ hΔ]; exact h2)).fderiv
        rw [hF, hG, he₁ Δ hΔ, he₂ Δ hΔ]
        have heq : (f₂ x0)⁻¹ • fderiv ℝ f₁ x0 - (f₁ x0 / f₂ x0 ^ 2) • fderiv ℝ f₂ x0 -
            ((f₂ x0)⁻¹ • fderiv ℝ (fm₁ Δ) x0 - (f₁ x0 / f₂ x0 ^ 2) • fderiv ℝ (fm₂ Δ) x0) =
            (f₂ x0)⁻¹ • (fderiv ℝ f₁ x0 - fderiv ℝ (fm₁ Δ) x0) -
            (f₁ x0 / f₂ x0 ^ 2) • (fderiv ℝ f₂ x0 - fderiv ℝ (fm₂ Δ) x0) := by
          rw [smul_sub, smul_sub]; abel
        rw [heq]
        have hb1' := hb1 Δ hΔ
        have hb2' := hb2 Δ hΔ
        have hΔ0 : 0 < Δ := hΔ.1
        have hp1 : Δ ^ Ng₁ ≤ Δbar ^ (Ng₁ - NF) * Δ ^ NF := by
          have : Δ ^ Ng₁ = Δ ^ (Ng₁ - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ0]; ring_nf
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ0.le _)
          apply Real.rpow_le_rpow hΔ0.le hΔ.2
          rw [hNF]; linarith [min_le_left Ng₁ Ng₂]
        have hp2 : Δ ^ Ng₂ ≤ Δbar ^ (Ng₂ - NF) * Δ ^ NF := by
          have : Δ ^ Ng₂ = Δ ^ (Ng₂ - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ0]; ring_nf
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ0.le _)
          apply Real.rpow_le_rpow hΔ0.le hΔ.2
          rw [hNF]; linarith [min_le_right Ng₁ Ng₂]
        calc _ ≤ ‖(f₂ x0)⁻¹ • (fderiv ℝ f₁ x0 - fderiv ℝ (fm₁ Δ) x0)‖ +
              ‖(f₁ x0 / f₂ x0 ^ 2) • (fderiv ℝ f₂ x0 - fderiv ℝ (fm₂ Δ) x0)‖ := norm_sub_le _ _
          _ = |1 / f₂ x0| * ‖fderiv ℝ f₁ x0 - fderiv ℝ (fm₁ Δ) x0‖ +
              |f₁ x0 / f₂ x0 ^ 2| * ‖fderiv ℝ f₂ x0 - fderiv ℝ (fm₂ Δ) x0‖ := by
            rw [norm_smul, norm_smul, one_div, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |1 / f₂ x0| * (κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF)) +
              |f₁ x0 / f₂ x0 ^ 2| * (κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF)) := by
            gcongr
            · exact hb1'.trans (mul_le_mul_of_nonneg_left hp1 hk1)
            · exact hb2'.trans (mul_le_mul_of_nonneg_left hp2 hk2)
          _ = K * Δ ^ NF := by rw [hK]; ring
      exact ⟨main, K, hNF0, hK0, main⟩

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_23_p2o_stage3 := @SurrogateOps.Supplement.theorem_23_p2o_stage3
