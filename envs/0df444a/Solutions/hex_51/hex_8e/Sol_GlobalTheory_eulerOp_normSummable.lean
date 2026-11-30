-- Prove2me | solution 1 for GlobalTheory.eulerOp_normSummable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:13:47.601812+00:00
-- url     : https://prove2.me/submissions/c76d38ab-d86d-44ad-9d4c-bf63e614f1a1

import Mathlib
import Definitions.hex_90.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableFinprodOfFiniteSupportEulerSumStatement
import Definitions.hex_01.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOneSubBoundedBelowOfSummableStatement
import Definitions.hex_ca.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerOperatorInjectiveEigenvector
import Theorems.hex_b5.hex_e0.Thm_GlobalTheory_T_summable_finprod_of_finite_support_euler_sum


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
theorem _root_.solution (ι : Type) [DecidableEq ι] (X : ι → Type) (x0 : ∀ v, X v) (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (a : ∀ v, X v → ℂ) (s : ι → ℝ) (B : (∀ v, X v) → (H →L[ℂ] H)) (ha0 : ∀ v, a v (x0 v) = 1) (hs : Summable s) (hC : ∀ v (C : Finset (X v)), x0 v ∉ C → ∑ x ∈ C, ‖a v x‖ ≤ s v) (hB : ∀ f, ‖B f‖ ≤ 1) :
    Summable (fun f : {f : ∀ v, X v // {w | f w ≠ x0 w}.Finite} => ‖(∏ᶠ v, a v (f.1 v)) • B f.1‖) := by
  have h1 := GlobalTheory.T.summable_finprod_of_finite_support_euler_sum ι X x0 (fun v x => ‖a v x‖) s (fun v x => norm_nonneg _) (by intro v; simp [ha0]) hs hC
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => ?_) h1
  rw [norm_smul]
  have hfin := f.2
  have e1 : (∏ᶠ v, a v (f.1 v)) = ∏ v ∈ hfin.toFinset, a v (f.1 v) := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    rw [Function.mem_mulSupport] at hw
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    intro h; exact hw (by simp [h, ha0])
  have e2 : (∏ᶠ v, ‖a v (f.1 v)‖) = ∏ v ∈ hfin.toFinset, ‖a v (f.1 v)‖ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    rw [Function.mem_mulSupport] at hw
    simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    intro h; exact hw (by simp [h, ha0])
  rw [e1, e2, norm_prod]
  calc (∏ v ∈ hfin.toFinset, ‖a v (f.1 v)‖) * ‖B f.1‖ ≤ (∏ v ∈ hfin.toFinset, ‖a v (f.1 v)‖) * 1 :=
        mul_le_mul_of_nonneg_left (hB _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := mul_one _
end GlobalTheory
