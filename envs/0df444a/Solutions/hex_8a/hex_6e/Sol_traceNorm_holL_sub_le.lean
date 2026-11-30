-- Prove2me | solution 1 for traceNorm_holL_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:22.912167+00:00
-- url     : https://prove2.me/submissions/e09a3c2c-a9c2-46ff-850d-5998a5781d6e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_6c.hex_47.Thm_norm_sum_inner_mul_inner_le
public import Theorems.hex_ab.hex_e0.Thm_exists_phase_sum
public import Theorems.hex_cc.hex_81.Thm_norm_holVec
public import Theorems.hex_bd.hex_a1.Thm_holL_eq_integral
public import Theorems.hex_84.hex_30.Thm_continuousOn_holVec
public import Theorems.hex_ef.hex_57.Thm_pairFun_apply
public import Theorems.hex_b6.hex_17.Thm_pairFun_rankOne
public import Theorems.hex_f1.hex_a7.Thm_norm_pairFun_rankOne_sub_le
public import Theorems.hex_13.hex_6e.Thm_continuous_rankOne
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r s : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) {δ₁ δ₂ K : ℝ}
    (hJ : ∀ θ ∈ Icc 0 (2 * π), |jac G s θ - jac G r θ| ≤ δ₁)
    (ha : ∀ θ ∈ Icc 0 (2 * π), ‖holVec G k s θ - holVec G k r θ‖ ≤ δ₂)
    (hK : ∀ θ ∈ Icc 0 (2 * π), |jac G r θ| ≤ K) :
    traceNorm (holL G k s - holL G k r) ≤
      ENNReal.ofReal (k ^ 2 / 2 * (2 * π) * (δ₁ + 2 * K * δ₂)) := by
  unfold traceNorm
  refine iSup_le fun n => iSup_le fun u => iSup_le fun v => iSup_le fun hu => iSup_le fun hv => ?_
  simp_rw [← ofReal_norm_eq_enorm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨ω, hω, hsum⟩ := exists_phase_sum fun i => ⟪u i, (holL G k s - holL G k r) (v i)⟫_ℂ
  set Λ := pairFun u v ω with hΛ
  have hΛL : ∀ t ∈ Ico (0 : ℝ) 1, Λ (holL G k t) = ((k ^ 2 / 2 : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * π), ((jac G t θ : ℝ) : ℂ) * Λ (rankOne (holVec G k t θ)) := by
    intro t ht
    have hint : IntervalIntegrable (fun θ => ((jac G t θ : ℝ) : ℂ) • rankOne (holVec G k t θ))
        volume 0 (2 * π) := by
      refine (ContinuousOn.smul (continuous_ofReal.comp (continuous_jac hG ht)).continuousOn
        ?_).intervalIntegrable_of_Icc two_pi_pos.le
      exact continuous_rankOne.comp_continuousOn (continuousOn_holVec k hG ht)
    rw [holL_eq_integral k hG ht, map_smul, smul_eq_mul]
    change _ * (Λ.restrictScalars ℝ) _ = _
    rw [← (Λ.restrictScalars ℝ).intervalIntegral_comp_comm hint]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp
  have hcont : ∀ t ∈ Ico (0 : ℝ) 1, ContinuousOn (fun θ => ((jac G t θ : ℝ) : ℂ) *
      Λ (rankOne (holVec G k t θ))) (Icc 0 (2 * π)) := fun t ht =>
    (continuous_ofReal.comp (continuous_jac hG ht)).continuousOn.mul
      (Λ.continuous.comp_continuousOn (continuous_rankOne.comp_continuousOn
        (continuousOn_holVec k hG ht)))
  have hP1 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ ∈ Icc 0 (2 * π), ‖Λ (rankOne (holVec G k t θ))‖ ≤ 1 := by
    intro t ht θ hθ
    rw [hΛ, pairFun_rankOne]
    refine (norm_sum_inner_mul_inner_le hu hv ω hω _ _).trans ?_
    rw [norm_holVec k hG ht hθ, mul_one]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ⟨le_rfl, two_pi_pos.le⟩)
  have hpt : ∀ θ ∈ Icc 0 (2 * π),
      ‖((jac G s θ : ℝ) : ℂ) * Λ (rankOne (holVec G k s θ)) -
        ((jac G r θ : ℝ) : ℂ) * Λ (rankOne (holVec G k r θ))‖ ≤ δ₁ + 2 * K * δ₂ := by
    intro θ hθ
    have heq : ((jac G s θ : ℝ) : ℂ) * Λ (rankOne (holVec G k s θ)) -
        ((jac G r θ : ℝ) : ℂ) * Λ (rankOne (holVec G k r θ)) =
        ((jac G s θ - jac G r θ : ℝ) : ℂ) * Λ (rankOne (holVec G k s θ)) +
        ((jac G r θ : ℝ) : ℂ) * (Λ (rankOne (holVec G k s θ)) - Λ (rankOne (holVec G k r θ))) := by
      push_cast; ring
    have hdiff : ‖Λ (rankOne (holVec G k s θ)) - Λ (rankOne (holVec G k r θ))‖ ≤ 2 * δ₂ := by
      rw [hΛ]
      refine (norm_pairFun_rankOne_sub_le hu hv hω _ _).trans ?_
      rw [norm_holVec k hG hs hθ, norm_holVec k hG hr hθ]
      linarith [ha θ hθ]
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have e1 : |jac G s θ - jac G r θ| * ‖Λ (rankOne (holVec G k s θ))‖ ≤ δ₁ * 1 :=
      mul_le_mul (hJ θ hθ) (hP1 s hs θ hθ) (norm_nonneg _) ((abs_nonneg _).trans (hJ θ hθ))
    have e2 : |jac G r θ| * ‖Λ (rankOne (holVec G k s θ)) - Λ (rankOne (holVec G k r θ))‖ ≤
        K * (2 * δ₂) := mul_le_mul (hK θ hθ) hdiff (norm_nonneg _) hK0
    linarith
  have hnorm : ∑ i, ‖⟪u i, (holL G k s - holL G k r) (v i)⟫_ℂ‖ =
      ‖Λ (holL G k s - holL G k r)‖ := by
    rw [hΛ, pairFun_apply, hsum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  rw [hnorm, map_sub, hΛL s hs, hΛL r hr, ← mul_sub,
    ← intervalIntegral.integral_sub ((hcont s hs).intervalIntegrable_of_Icc two_pi_pos.le)
      ((hcont r hr).intervalIntegrable_of_Icc two_pi_pos.le), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => hpt θ ?_).trans ?_
  · rw [uIoc_of_le two_pi_pos.le] at hθ
    exact Ioc_subset_Icc_self hθ
  · rw [sub_zero, abs_of_pos two_pi_pos, mul_comm]
