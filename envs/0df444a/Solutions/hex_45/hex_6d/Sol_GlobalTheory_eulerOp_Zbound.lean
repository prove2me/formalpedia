-- Prove2me | solution 1 for GlobalTheory.eulerOp_Zbound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:57.581866+00:00
-- url     : https://prove2.me/submissions/3354f263-5112-4e18-aae6-6b26a23b1f9b

import Mathlib
import Definitions.hex_90.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSumStatement
import Definitions.hex_01.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummableStatement
import Definitions.hex_ca.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerOperatorInjectiveEigenvector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [DecidableEq ι] (X : ι → Type) (x0 : ∀ v, X v) (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (a : ∀ v, X v → ℂ) (s : ι → ℝ) (B : (∀ v, X v) → (H →L[ℂ] H)) (Z : ι → (H →L[ℂ] H)), (∀ v, a v (x0 v) = 1) → (∀ v (C : Finset (X v)), x0 v ∉ C → ∑ x ∈ C, ‖a v x‖ ≤ s v) → (∀ f, ‖B f‖ ≤ 1) → B x0 = 1 → (∀ v (f : ∀ v, X v), {w | f w ≠ x0 w}.Finite → f v = x0 v → HasSum (fun x => a v x • B (Function.update f v x)) (B f * Z v)) → ∀ v, ‖Z v - 1‖ ≤ s v := by
  intro ι _ X x0 H _ _ _ a s B Z ha0 hC hB hB0 hZ v
  classical
  have h := hZ v x0 (by simp) rfl
  rw [hB0, one_mul] at h
  have ht0 : a v (x0 v) • B (Function.update x0 v (x0 v)) = 1 := by simp [ha0, hB0]
  have h2 := h.update (x0 v) 0
  rw [ht0] at h2
  let g : X v → ℝ := fun x => if x = x0 v then 0 else ‖a v x‖
  have hg0 : 0 ≤ g := fun x => by simp only [g]; split_ifs <;> simp
  have hgsum : ∀ u : Finset (X v), ∑ x ∈ u, g x ≤ s v := by
    intro u
    have e : ∑ x ∈ u, g x = ∑ x ∈ u.filter (fun x => ¬ x = x0 v), ‖a v x‖ := by
      simp only [g]; rw [Finset.sum_ite]; simp
    rw [e]; exact hC v _ (by simp)
  have hgs : Summable g := summable_of_sum_le hg0 hgsum
  have h3 := h2.norm_le_of_bounded hgs.hasSum (fun x => ?_)
  · calc ‖Z v - 1‖ = ‖0 - 1 + Z v‖ := by congr 1; abel
      _ ≤ ∑' x, g x := h3
      _ ≤ s v := hgs.tsum_le_of_sum_le hgsum
  · by_cases hx : x = x0 v
    · rw [hx]; simp [g]
    · rw [Function.update_of_ne hx]
      simp only [g, if_neg hx, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)).trans (by simp)
end GlobalTheory
