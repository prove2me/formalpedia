-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.compactSmoothNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:02:22.790926+00:00
-- url     : https://prove2.me/submissions/457092f2-1a2e-4dc8-8d9f-ca74c9216c08

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : ContDiff ℝ 2 f)
    (hN : ∀ y, 0 ≤ f y) (hLeft : ∀ y ≤ -A, f y = 0) (hRight : ∀ y ≥ A, f y = 0) :
    ∃ c > (0:ℝ), let g (y : ℝ) := c*f y
      ContDiff ℝ 2 g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (∀ y ≤ -A, g y = 0) ∧ (∀ y ≥ A, g y = 0) ∧
      ∃ M ≥ (0:ℝ), (∀ y, ‖deriv g y‖ ≤ M) ∧ (∀ u v, |g u-g v| ≤ M*|u-v|) := by
  obtain ⟨N,hN'⟩ := (isCompact_Icc : IsCompact (Icc (-A) A)).exists_bound_of_continuousOn hf.continuous.continuousOn
  let K := max 1 N
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let c := K⁻¹
  have hc : 0 < c := inv_pos.mpr hK
  let g (y : ℝ) := c*f y
  have hg : ContDiff ℝ 2 g := (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => c)).mul hf
  have hS : HasCompactSupport g := by
    refine exists_compact_iff_hasCompactSupport.1 ⟨Icc (-A) A,isCompact_Icc,?_⟩
    intro x hx
    by_cases H : x ≤ -A
    · simp [g,hLeft x H]
    · have h : A ≤ x := by
        by_contra! h
        exact hx ⟨(lt_of_not_ge H).le,h.le⟩
      simp [g,hRight x h]
  refine ⟨c,hc,hg,?_,fun y hy => by simp [g,hLeft y hy],
    fun y hy => by simp [g,hRight y hy],?_⟩
  · intro y
    refine ⟨mul_nonneg hc.le (hN y),?_⟩
    have H : f y ≤ K := by
      by_cases h : y ∈ Icc (-A) A
      · exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hN' y h : |f y| ≤ N).trans (le_max_right _ _))
      · unfold K at *
        by_cases hy : y ≤ -A
        · rw [hLeft _ hy]; exact zero_le_one.trans (le_max_left _ _)
        · have hh : A ≤ y := by
            by_contra! hy'
            exact h ⟨(lt_of_not_ge hy).le,hy'.le⟩
          rw [hRight _ hh]; exact zero_le_one.trans (le_max_left _ _)
    change K⁻¹*f y ≤ 1
    exact (mul_le_mul_of_nonneg_left H hc.le).trans_eq (inv_mul_cancel₀ hK.ne')
  · obtain ⟨M,hM⟩ := hS.deriv.exists_bound_of_continuousOn (hg.continuous_deriv (by norm_num)).continuousOn
    have hD (z : ℝ) : ‖deriv g z‖ ≤ max 0 M := by
      by_cases H : z ∈ tsupport (deriv g)
      · exact (hM z H).trans (le_max_right _ _)
      · have hZ : deriv g z = 0 := Function.notMem_support.mp (fun h => H (subset_closure h))
        rw [hZ,norm_zero]
        exact le_max_left _ _
    refine ⟨max 0 M,le_max_left _ _,hD,?_⟩
    intro u v
    rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hg.differentiable (by norm_num) z) (fun z _ => hD z)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ v) (mem_univ u)
