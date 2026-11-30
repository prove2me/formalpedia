-- Prove2me | solution 1 for eigenphases_near_resonance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:17:11.096972+00:00
-- url     : https://prove2.me/submissions/583102a8-8f11-4b43-97cc-d99951021846

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_91.hex_6a.Thm_herglotz_dirichlet_pole
public import Theorems.hex_0a.hex_75.Thm_herglotz_key_ineq
public import Theorems.hex_20.hex_20.Thm_arc_eigen_of_conj
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_2b.hex_78.Thm_IsAdmissiblePath_isCompactOperator
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ae.hex_e0.Thm_herglotzVec_sum
public import Theorems.hex_b7.hex_68.Thm_holR_mem_unitary
public import Theorems.hex_f4.hex_33.Thm_holU_mem_unitary
public import Theorems.hex_80.hex_8b.Thm_holonomy_path


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2))
    {α : ℝ} (hα : α ∈ Ioo π (2 * π)) :
    ∀ᶠ r in 𝓝[<] rs,
      (∀ j : ℕ, 1 ≤ j → dirichletEigenvalue (F '' ball 0 r) j ≠ ENNReal.ofReal (k ^ 2)) →
      ∃ (u : Fin J.card → L2N) (θ : Fin J.card → ℝ), Orthonormal ℂ u ∧
        (∀ i, θ i ∈ Ioo α (2 * π)) ∧ ∀ i, holU F k r (u i) = exp (θ i * I) • u i := by
  classical
  -- a uniform bound for `|γ_r'|`
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall (0 : ℂ) 1, ‖deriv F z‖ ≤ M :=
    (isCompact_closedBall 0 1).exists_bound_of_continuousOn
      ((hF.deriv hU).continuousOn.mono hDU)
  have hdAng : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, ‖dAng F r θ‖ ≤ max M 0 := by
    intro r hr θ
    have hz : (r : ℂ) * exp (θ * I) ∈ closedBall (0 : ℂ) 1 := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr.1, hr.2]
    simp only [dAng, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_one, abs_of_nonneg hr.1]
    calc r * ‖deriv F (r * exp (θ * I))‖ ≤ 1 * max M 0 :=
          mul_le_mul hr.2 ((hM _ hz).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  -- the constants
  have hα2 : α / 2 ∈ Ioo (π / 2) π :=
    ⟨by linarith [hα.1, hα.2, pi_pos], by linarith [hα.1, hα.2, pi_pos]⟩
  have hc : Real.cot (α / 2) < 0 := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt hα2.1 (by linarith [hα2.2, pi_pos]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα2.1, pi_pos]) hα2.2)
  have hD0 : 0 < -Real.cot (α / 2) := by linarith
  have hcore := herglotz_dirichlet_pole F U hU hDU hF hinj hk hrs J hJ
    ((-Real.cot (α / 2) + 2) * (k ^ 2 / 4 * (max M 0) ^ 2 * (2 * π)))
  have hnear : ∀ᶠ r in 𝓝[<] rs, r ∈ Ioo (rs / 2) rs := Ioo_mem_nhdsLT (by linarith [hrs.1])
  filter_upwards [hcore, hnear] with r hr hrI hnonres
  obtain ⟨a, ha⟩ := hr hnonres
  have hr0 : 0 < r := by linarith [hrI.1, hrs.1]
  have hr1 : r < 1 := lt_of_lt_of_le hrI.2 hrs.2
  have hcirc : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U := fun θ => hDU (by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hr1.le])
  have hseg : ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) ∈ U := fun s hs => hDU (by
    simp [abs_of_nonneg hs.1, hs.2.le])
  obtain ⟨hVu, -, -⟩ := holU_mem_unitary k hU hF hseg ⟨hr0.le, hr1⟩ hcirc
  have hRu := holR_mem_unitary k hU hF hseg ⟨hr0.le, hr1⟩
  have hUeq : holU F k r = star (holR F k r) * star (holV F k r) * holR F k r := by
    rw [holU, holH, star_mul, star_mul, star_star, mul_assoc]
  have hG : DifferentiableOn ℂ F (ball 0 1) := hF.mono (ball_subset_closedBall.trans hDU)
  have hinj' : InjOn F (ball 0 1) := hinj.mono (ball_subset_closedBall.trans hDU)
  have hC := (holonomy_path k hG hinj' hk hr0 hr1).1.isCompactOperator ⟨hr0.le, le_rfl⟩
  rw [hUeq] at hC ⊢
  refine arc_eigen_of_conj hRu hVu hC ⟨by linarith [hα.1, pi_pos], hα.2⟩
    (fun i => herglotzVec k (a i) (F (r * exp ((0 : ℝ) * I)))) ?_
  intro cc hcc
  rw [← herglotzVec_sum k a cc]
  exact herglotz_key_ineq F hU hF hcirc (hdAng r ⟨hr0.le, hr1.le⟩) hD0 _ (ha cc hcc)
