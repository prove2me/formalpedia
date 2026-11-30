-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.elliptic_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:07:42.233285+00:00
-- url     : https://prove2.me/submissions/e957823e-e3f1-4871-a619-841259c2763c

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_d1.hex_6b.Thm_GroundTheory_Automorphic_Sobolev_exists_prinSymbol_lower_bound
import Theorems.hex_81.hex_03.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_le_hsD
import Theorems.hex_c3.hex_dc.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_derivative_le_frozen_operator
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_eb.hex_12.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_add_le_alt
import Theorems.hex_af.hex_26.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_const_mul
import Theorems.hex_7c.hex_8e.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_finset_sum_le
import Theorems.hex_f5.hex_31.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_le_of_abs_le
import Theorems.hex_81.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_nonneg_alt
import Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
import Theorems.hex_78.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_pdT_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply


section
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
section Plancherel
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Plancherel
section Symbol
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Symbol
section Helpers
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
private theorem continuous_pdT' (hv : ContDiff ℝ ∞ v) {k : ℕ} (J : Fin k → Fin n) :
    Continuous (pdT J v) :=
  (continuous_eval_const _).comp (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top))
private theorem pdT_eq_zero' {k : ℕ} (J : Fin k → Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport v) : pdT J v x = 0 := by
  have : iteratedFDeriv ℝ k v x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset k h)
  rw [pdT_apply, this, zero_apply]
private theorem continuous_hsD' (hv : ContDiff ℝ ∞ v) (k : ℕ) : Continuous (hsD k v) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun J _ ↦ (continuous_pdT' hv J).norm.pow 2)
private theorem hsD_eq_zero' (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport v) :
    hsD k v x = 0 := by
  simp [hsD, pdT_eq_zero' _ hx]
private theorem memLp_hsD' (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (k : ℕ) :
    MemLp (hsD k v) 2 volume :=
  memLp_two_of_continuous_hasCompactSupport (continuous_hsD' hv k) (hvc.mono' fun x hx ↦ by
    by_contra h
    exact hx (hsD_eq_zero' k h))
private theorem pderiv_eq_zero' (α : Fin n → ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport v) : pderiv α v x = 0 := by
  have h := norm_pderiv_le_hsD (v := v) α x
  rw [hsD_eq_zero' _ hx] at h
  exact norm_le_zero_iff.1 h
private theorem continuous_pderiv' (hv : ContDiff ℝ ∞ v) (α : Fin n → ℕ) :
    Continuous (pderiv α v) :=
  (continuous_eval_const _).comp (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top))
end Helpers
section Estimate
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Estimate
section Pointwise
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Pointwise
end
end GroundTheory.Automorphic.Sobolev
end

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (hnm : 0 < n ∨ 1 ≤ m) (hA : ∀ α ∈ A, mabs α ≤ m)
    (ha : ∀ α ∈ A, Continuous (a α)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hell : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → prinSymbol A a m x₀ ξ ≠ 0) :
    ∃ R₀ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ v : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ Metric.ball x₀ R₀ →
      l2n (hsD m v) ≤ C₀ * (l2n (fun x ↦ ‖diffOp A a v x‖) +
        ∑ j ∈ Finset.range m, l2n (hsD j v)) := by
  obtain ⟨c, hc, hσ⟩ := exists_prinSymbol_lower_bound hnm hell
  set N : ℝ := (A.card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Metric.closedBall x₀ 1, ∀ α ∈ A, ‖a α x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
      (f := fun x ↦ ∑ α ∈ A, ‖a α x‖)
      (continuous_finsetSum _ fun α hα ↦ (ha α hα).norm).continuousOn
    refine ⟨M, fun x hx α hα ↦ ?_⟩
    have h := hM x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h
    exact (Finset.single_le_sum (f := fun β ↦ ‖a β x‖) (fun β _ ↦ norm_nonneg (a β x)) hα).trans h
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  set ε := c / (2 * (N + 1))
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ x in nhds x₀, ∀ α ∈ A, ‖a α x - a α x₀‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro α hα
    filter_upwards [Metric.tendsto_nhds.1 ((ha α hα).tendsto x₀) ε hε] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δ 1, lt_min hδ one_pos, 2 * c⁻¹ * max 1 (M' * N), by positivity,
    fun v hv hvc hsupp ↦ ?_⟩
  set X := l2n (hsD m v)
  set Y := ∑ j ∈ Finset.range m, l2n (hsD j v)
  set Z := l2n (fun x ↦ ‖diffOp A a v x‖)
  have hX0 : 0 ≤ X := l2Norm_nonneg_alt _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ l2Norm_nonneg_alt _
  have hZ0 : 0 ≤ Z := l2Norm_nonneg_alt _

  have hpt : ∀ x, ‖frozenOp A a m x₀ v x‖ ≤ ‖diffOp A a v x‖ + (ε * N) * hsD m v x +
      (M' * N) * ∑ j ∈ Finset.range m, hsD j v x := by
    intro x
    have hsplit : diffOp A a v x = (∑ α ∈ A with mabs α = m, a α x * pderiv α v x) +
        ∑ α ∈ A with ¬ mabs α = m, a α x * pderiv α v x :=
      (Finset.sum_filter_add_sum_filter_not A _ _).symm
    have hfz : frozenOp A a m x₀ v x = diffOp A a v x -
        (∑ α ∈ A with mabs α = m, (a α x - a α x₀) * pderiv α v x) -
        ∑ α ∈ A with ¬ mabs α = m, a α x * pderiv α v x := by
      rw [hsplit, frozenOp]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have h1 : ∀ α ∈ A, ‖(a α x - a α x₀) * pderiv α v x‖ ≤ ε * hsD (mabs α) v x := by
      intro α hα
      by_cases hx : x ∈ tsupport v
      · have hxb := hsupp hx
        rw [Metric.mem_ball] at hxb
        rw [norm_mul]
        exact mul_le_mul (hδε (lt_of_lt_of_le hxb (min_le_left _ _)) α hα).le
          (norm_pderiv_le_hsD α x) (norm_nonneg _) hε.le
      · rw [pderiv_eq_zero' α hx, mul_zero, norm_zero]
        exact mul_nonneg hε.le (hsD_nonneg _ _ _)
    have h2 : ∀ α ∈ A, ‖a α x * pderiv α v x‖ ≤ M' * hsD (mabs α) v x := by
      intro α hα
      by_cases hx : x ∈ tsupport v
      · have hxb := hsupp hx
        rw [Metric.mem_ball] at hxb
        have hxc : x ∈ Metric.closedBall x₀ 1 :=
          Metric.mem_closedBall.2 (lt_of_lt_of_le hxb (min_le_right _ _)).le
        rw [norm_mul]
        exact mul_le_mul ((hM x hxc α hα).trans (le_max_left _ _))
          (norm_pderiv_le_hsD α x) (norm_nonneg _) hM'
      · rw [pderiv_eq_zero' α hx, mul_zero, norm_zero]
        exact mul_nonneg hM' (hsD_nonneg _ _ _)
    have h3 : ‖∑ α ∈ A with mabs α = m, (a α x - a α x₀) * pderiv α v x‖ ≤
        (ε * N) * hsD m v x := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ α ∈ A with mabs α = m, ‖(a α x - a α x₀) * pderiv α v x‖
          ≤ ∑ α ∈ A with mabs α = m, ε * hsD m v x := by
            refine Finset.sum_le_sum fun α hα ↦ ?_
            rw [Finset.mem_filter] at hα
            have := h1 α hα.1
            rwa [hα.2] at this
        _ ≤ ∑ α ∈ A, ε * hsD m v x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ mul_nonneg hε.le (hsD_nonneg _ _ _)
        _ = (ε * N) * hsD m v x := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h4 : ‖∑ α ∈ A with ¬ mabs α = m, a α x * pderiv α v x‖ ≤
        (M' * N) * ∑ j ∈ Finset.range m, hsD j v x := by
      refine (norm_sum_le _ _).trans ?_
      have hS : 0 ≤ ∑ j ∈ Finset.range m, hsD j v x :=
        Finset.sum_nonneg fun _ _ ↦ hsD_nonneg _ _ _
      calc ∑ α ∈ A with ¬ mabs α = m, ‖a α x * pderiv α v x‖
          ≤ ∑ α ∈ A with ¬ mabs α = m, M' * ∑ j ∈ Finset.range m, hsD j v x := by
            refine Finset.sum_le_sum fun α hα ↦ ?_
            rw [Finset.mem_filter] at hα
            refine (h2 α hα.1).trans (mul_le_mul_of_nonneg_left ?_ hM')
            have hlt : mabs α < m := lt_of_le_of_ne (hA α hα.1) hα.2
            exact Finset.single_le_sum (f := fun j ↦ hsD j v x) (fun _ _ ↦ hsD_nonneg _ _ _)
              (Finset.mem_range.2 hlt)
        _ ≤ ∑ α ∈ A, M' * ∑ j ∈ Finset.range m, hsD j v x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ mul_nonneg hM' hS
        _ = (M' * N) * ∑ j ∈ Finset.range m, hsD j v x := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfz]
    calc ‖diffOp A a v x - (∑ α ∈ A with mabs α = m, (a α x - a α x₀) * pderiv α v x) -
          ∑ α ∈ A with ¬ mabs α = m, a α x * pderiv α v x‖
        ≤ ‖diffOp A a v x‖ + ‖∑ α ∈ A with mabs α = m, (a α x - a α x₀) * pderiv α v x‖ +
          ‖∑ α ∈ A with ¬ mabs α = m, a α x * pderiv α v x‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ _ := by gcongr

  have hDv : MemLp (fun x ↦ ‖diffOp A a v x‖) 2 volume := by
    refine memLp_two_of_continuous_hasCompactSupport ?_ (hvc.mono' fun x hx ↦ ?_)
    · exact (continuous_finsetSum _ fun α hα ↦ (ha α hα).mul (continuous_pderiv' hv α)).norm
    · by_contra h
      apply hx
      simp [diffOp, pderiv_eq_zero' _ h]
  have hHm := memLp_hsD' hv hvc m
  have hHs : MemLp (fun x ↦ ∑ j ∈ Finset.range m, hsD j v x) 2 volume := by
    exact memLp_finsetSum (Finset.range m) fun j _ ↦ memLp_hsD' hv hvc j
  have hR1 : MemLp (fun x ↦ (ε * N) * hsD m v x) 2 volume := hHm.const_mul _
  have hR2 : MemLp (fun x ↦ (M' * N) * ∑ j ∈ Finset.range m, hsD j v x) 2 volume :=
    hHs.const_mul _
  have hfrozen : l2n (fun x ↦ ‖frozenOp A a m x₀ v x‖) ≤ Z + (ε * N) * X + (M' * N) * Y := by
    have hR : MemLp (fun x ↦ ‖diffOp A a v x‖ + (ε * N) * hsD m v x +
        (M' * N) * ∑ j ∈ Finset.range m, hsD j v x) 2 volume := (hDv.add hR1).add hR2
    have hFc : Continuous (fun x ↦ ‖frozenOp A a m x₀ v x‖) :=
      (continuous_finsetSum _ fun α _ ↦ continuous_const.mul (continuous_pderiv' hv α)).norm
    refine (l2Norm_le_of_abs_le hR hFc.aestronglyMeasurable fun x ↦ ?_).trans ?_
    · rw [abs_of_nonneg (norm_nonneg _)]
      exact hpt x
    refine (l2Norm_add_le_alt (hDv.add hR1) hR2).trans ?_
    refine (add_le_add (l2Norm_add_le_alt hDv hR1) le_rfl).trans ?_
    rw [l2Norm_const_mul, l2Norm_const_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have hY : l2n (fun x ↦ ∑ j ∈ Finset.range m, hsD j v x) ≤ Y :=
      l2Norm_finset_sum_le _ _ fun j _ ↦ memLp_hsD' hv hvc j
    gcongr
  have hmain : X ≤ c⁻¹ * (Z + ε * N * X + M' * N * Y) := (l2Norm_derivative_le_frozen_operator hc hσ hv hvc).trans
    (mul_le_mul_of_nonneg_left hfrozen (inv_nonneg.2 hc.le))

  have hεN : c⁻¹ * (ε * N) ≤ 1 / 2 := by
    have : c⁻¹ * (ε * N) = N / (2 * (N + 1)) := by
      simp only [ε]
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have e1 : c⁻¹ * (Z + ε * N * X + M' * N * Y) =
      c⁻¹ * Z + (c⁻¹ * (ε * N)) * X + c⁻¹ * (M' * N * Y) := by ring
  have e2 : (c⁻¹ * (ε * N)) * X ≤ (1 / 2) * X := mul_le_mul_of_nonneg_right hεN hX0
  have hX : X ≤ 2 * c⁻¹ * (Z + (M' * N) * Y) := by
    have h6 : X ≤ c⁻¹ * Z + (1 / 2) * X + c⁻¹ * (M' * N * Y) := by
      rw [e1] at hmain; linarith
    have e3 : 2 * c⁻¹ * (Z + M' * N * Y) = 2 * (c⁻¹ * Z) + 2 * (c⁻¹ * (M' * N * Y)) := by ring
    rw [e3]; linarith
  calc X ≤ 2 * c⁻¹ * (Z + (M' * N) * Y) := hX
    _ ≤ 2 * c⁻¹ * (max 1 (M' * N) * Z + max 1 (M' * N) * Y) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact le_mul_of_one_le_left hZ0 (le_max_left _ _)
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hY0
    _ = 2 * c⁻¹ * max 1 (M' * N) * (Z + Y) := by ring
end GroundTheory.Automorphic.Sobolev
