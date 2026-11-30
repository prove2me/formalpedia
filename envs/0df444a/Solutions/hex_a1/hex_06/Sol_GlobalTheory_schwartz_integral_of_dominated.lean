-- Prove2me | solution 1 for GlobalTheory.schwartz_integral_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:20.311002+00:00
-- url     : https://prove2.me/submissions/461ae73a-ce80-403e-9aee-4db065f9f39b

import Mathlib
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExists
import Theorems.hex_10.hex_27.Thm_GlobalTheory_mul_norm_integral_le_of_mul_norm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V α : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace α] (μ : Measure α) (F : α → SchwartzMap V ℂ)
    (hmeas : ∀ (m : ℕ) (t : V), AEStronglyMeasurable (fun k => iteratedFDeriv ℝ m (F k) t) μ)
    (hbd : ∀ n m : ℕ, ∃ Bd : α → ℝ, Integrable Bd μ ∧
      ∀ k t, ‖t‖ ^ n * ‖iteratedFDeriv ℝ m (F k) t‖ ≤ Bd k) :
    ∃ g : SchwartzMap V ℂ, (∀ t, g t = ∫ k, F k t ∂μ) ∧
      ∀ m t, iteratedFDeriv ℝ m g t = ∫ k, iteratedFDeriv ℝ m (F k) t ∂μ := by
  have hint : ∀ m t, Integrable (fun k => iteratedFDeriv ℝ m (F k) t) μ := by
    intro m t
    obtain ⟨B, hBi, hB⟩ := hbd 0 m
    refine hBi.mono' (hmeas m t) (Filter.Eventually.of_forall fun k => ?_)
    simpa using hB k t
  have hdiff : ∀ m k, Differentiable ℝ (iteratedFDeriv ℝ m (F k)) := fun m k =>
    (F k).smooth'.differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  have hder : ∀ m t, HasFDerivAt (fun t => ∫ k, iteratedFDeriv ℝ m (F k) t ∂μ)
      (∫ k, fderiv ℝ (iteratedFDeriv ℝ m (F k)) t ∂μ) t := by
    intro m t
    obtain ⟨B, hBi, hB⟩ := hbd 0 (m + 1)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (F' := fun x k => fderiv ℝ (iteratedFDeriv ℝ m (F k)) x) (bound := B)
      Filter.univ_mem (Filter.Eventually.of_forall fun x => hmeas m x) (hint m t) ?_ ?_ hBi ?_
    · have : (fun k => fderiv ℝ (iteratedFDeriv ℝ m (F k)) t) = fun k =>
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) ℂ)
            (iteratedFDeriv ℝ (m + 1) (F k) t) := by
        funext k; rfl
      rw [this]
      exact (LinearIsometryEquiv.continuous _).comp_aestronglyMeasurable (hmeas (m + 1) t)
    · exact Filter.Eventually.of_forall fun k x _ => by
        rw [norm_fderiv_iteratedFDeriv (𝕜 := ℝ)]; simpa using hB k x
    · exact Filter.Eventually.of_forall fun k x _ => (hdiff m k x).hasFDerivAt
  set g0 : V → ℂ := fun t => ∫ k, F k t ∂μ with hg0
  have hiter : ∀ m : ℕ, iteratedFDeriv ℝ m g0 = fun t => ∫ k, iteratedFDeriv ℝ m (F k) t ∂μ := by
    intro m
    induction m with
    | zero =>
      funext t
      exact ((continuousMultilinearCurryFin0 ℝ V ℂ).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun k => F k t)).symm
    | succ m ih =>
      funext t
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hder m t).fderiv]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) ℂ).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun k => fderiv ℝ (iteratedFDeriv ℝ m (F k)) t)).symm
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g0 :=
    contDiff_of_differentiable_iteratedFDeriv fun m _ => by
      rw [hiter m]; exact fun t => (hder m t).differentiableAt
  have hdecay : ∀ n m : ℕ, ∃ C, ∀ x, ‖x‖ ^ n * ‖iteratedFDeriv ℝ m g0 x‖ ≤ C := by
    intro n m
    obtain ⟨B, hBi, hB⟩ := hbd n m
    refine ⟨∫ k, B k ∂μ, fun x => ?_⟩
    rw [hiter m]
    exact mul_norm_integral_le_of_mul_norm_le μ _ B _ (by positivity) hBi fun k => hB k x
  exact ⟨⟨g0, hsmooth, hdecay⟩, fun t => rfl, fun m t => congrFun (hiter m) t⟩
end GlobalTheory
