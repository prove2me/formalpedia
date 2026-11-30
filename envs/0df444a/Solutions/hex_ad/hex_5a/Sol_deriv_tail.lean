-- Prove2me | solution 1 for deriv_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:12:30.349132+00:00
-- url     : https://prove2.me/submissions/f12c948b-36f9-4859-aae2-b2afd95c47e5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_64.hex_71.Thm_continuous_fderiv_polar_comp
public import Theorems.hex_fc.hex_9a.Thm_continuous_fderiv_fderiv_polar_comp
public import Theorems.hex_41.hex_8a.Thm_cf_tail_le
public import Theorems.hex_09.hex_7a.Thm_summable_norm_cf
public import Theorems.hex_69.hex_b5.Thm_exp_two_pi_mul_I_eq
public import Theorems.hex_f0.hex_5a.Thm_hasDerivAt_fderiv_polar
public import Theorems.hex_f5.hex_9b.Thm_polar_mem_closedBall

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (ball 0 R)) {R2 M : ℝ} (hR2 : R2 < R)
    (hM : ∀ z ∈ closedBall (0 : ℂ) R2, ‖fderiv ℝ ψ z‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ M)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 R2) (c : ℂ) (hc : ‖c‖ = 1) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m => ‖cf (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * c)) m‖) ∧
      ∑' m : ℤ, (if N < m.natAbs then
          ‖cf (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * c)) m‖ else 0) ≤
        t * ((R2 + 1) * M) ^ 2 / 2 +
          (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) := by
  have habs : |ρ| < R := by rw [abs_of_pos hρ.1]; linarith [hρ.2]
  have dF := hasDerivAt_fderiv_polar hψ habs c
  have cL := continuous_fderiv_polar_comp hψ habs
  have cB := continuous_fderiv_fderiv_polar_comp hψ habs
  have cF' : Continuous fun θ : ℝ =>
      fderiv ℝ (fderiv ℝ ψ) (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I) (cexp (θ * I) * c) +
        fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * I * c) :=
    ((cB.clm_apply (by fun_prop)).clm_apply (by fun_prop)).add (cL.clm_apply (by fun_prop))
  have hper : (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * c)) (2 * π) =
      (fun θ : ℝ => fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * c)) 0 := by
    simp only; rw [exp_two_pi_mul_I_eq]
  have hB : ∀ θ : ℝ, ‖fderiv ℝ (fderiv ℝ ψ) (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)
      (cexp (θ * I) * c) + fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * I * c)‖ ≤
        (R2 + 1) * M := by
    intro θ
    obtain ⟨h1, h2⟩ := hM _ (polar_mem_closedBall hρ θ)
    have n1 : ‖(ρ : ℂ) * cexp (θ * I) * I‖ = ρ := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ.1]
    have n2 : ‖cexp (θ * I) * c‖ = 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hc, one_mul]
    have n3 : ‖cexp (θ * I) * I * c‖ = 1 := by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, hc, Complex.norm_I]; norm_num
    have b1 : ‖fderiv ℝ (fderiv ℝ ψ) (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)
        (cexp (θ * I) * c)‖ ≤ R2 * M := by
      refine ((fderiv ℝ (fderiv ℝ ψ) _).le_opNorm₂ _ _).trans ?_
      rw [n1, n2, mul_one]
      have := norm_nonneg (fderiv ℝ (fderiv ℝ ψ) ((ρ : ℂ) * cexp (θ * I)))
      nlinarith [hρ.1, hρ.2]
    have b2 : ‖fderiv ℝ ψ (ρ * cexp (θ * I)) (cexp (θ * I) * I * c)‖ ≤ M := by
      refine ((fderiv ℝ ψ _).le_opNorm _).trans ?_
      rw [n3, mul_one]; exact h1
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ R2 * M + M := add_le_add b1 b2
      _ = (R2 + 1) * M := by ring
  exact ⟨summable_norm_cf dF cF' hper hB, (cf_tail_le dF cF' hper hB N ht).2⟩
