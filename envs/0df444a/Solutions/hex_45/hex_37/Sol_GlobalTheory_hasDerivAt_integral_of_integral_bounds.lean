-- Prove2me | solution 1 for GlobalTheory.hasDerivAt_integral_of_integral_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:53:25.312799+00:00
-- url     : https://prove2.me/submissions/3ab50838-1d57-4ed6-81fa-21e3330b4199

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
import Theorems.hex_f7.hex_27.Thm_GlobalTheory_integral_norm_sub_le_of_hasDerivAt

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
open Set Filter Topology
namespace GlobalTheory
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F F₁ F₂ : ℝ → α → ℂ) (B : ℝ)
    (h1 : ∀ x s, HasDerivAt (fun r => F r x) (F₁ s x) s)
    (h2 : ∀ x s, HasDerivAt (fun r => F₁ r x) (F₂ s x) s)
    (i0 : ∀ s, Integrable (F s) μ) (i1 : ∀ s, Integrable (F₁ s) μ)
    (i2 : ∀ s, Integrable (F₂ s) μ)
    (_b1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ x, ‖F₁ s x‖ ∂μ ≤ B)
    (b2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ x, ‖F₂ s x‖ ∂μ ≤ B) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F₁ 0 x ∂μ) 0 := by
  have hB : 0 ≤ B := le_trans (integral_nonneg fun x => norm_nonneg _) (b2 0 (by simp))
  have hsub : ∀ t ∈ Icc (-1 : ℝ) 1, uIcc 0 t ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    uIcc_subset_Icc (by simp) ht
  have A : ∀ s ∈ Icc (-1 : ℝ) 1, ∫ x, ‖F₁ s x - F₁ 0 x‖ ∂μ ≤ B * |s| := fun s hs => by
    simpa using integral_norm_sub_le_of_hasDerivAt μ F₁ F₂ h2 i1 i2 0 s B
      fun r hr => b2 r (hsub s hs hr)
  have Bd : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖(∫ x, F t x ∂μ) - (∫ x, F 0 x ∂μ) - t • ∫ x, F₁ 0 x ∂μ‖ ≤ B * |t| * |t| := by
    intro t ht
    have := integral_norm_sub_le_of_hasDerivAt μ (fun s x => F s x - s • F₁ 0 x)
      (fun s x => F₁ s x - F₁ 0 x)
      (fun x s => by simpa using (h1 x s).fun_sub ((hasDerivAt_id' s).smul_const (F₁ 0 x)))
      (fun s => (i0 s).sub ((i1 0).smul s)) (fun s => (i1 s).sub (i1 0)) 0 t (B * |t|)
      (fun r hr => (A r (hsub t ht hr)).trans (mul_le_mul_of_nonneg_left
        (by simpa using abs_sub_left_of_mem_uIcc hr) hB))
    rw [← integral_smul, ← integral_sub (i0 t) (i0 0),
      ← integral_sub (f := fun x => F t x - F 0 x) (g := fun x => t • F₁ 0 x)
        ((i0 t).sub (i0 0)) ((i1 0).smul t)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [sub_zero] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext x
    congr 1
    rw [zero_smul]
    ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_
    (Asymptotics.isLittleO_pow_id (by norm_num))
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with t ht
  refine (Bd t ht).trans (le_of_eq ?_)
  rw [norm_pow, Real.norm_eq_abs]
  ring
end GlobalTheory
