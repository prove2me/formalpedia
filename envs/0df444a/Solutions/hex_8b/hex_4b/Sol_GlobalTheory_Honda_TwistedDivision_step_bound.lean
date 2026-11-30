-- Prove2me | solution 1 for GlobalTheory.Honda.TwistedDivision.step_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:10:11.257303+00:00
-- url     : https://prove2.me/submissions/130e65a5-74fb-4d29-b2df-6a106eb1f68b

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
import Theorems.hex_ad.hex_01.Thm_GlobalTheory_Honda_TwistedDivision_norm_sub_le_max_of_ultrametric_field
import Theorems.hex_ea.hex_86.Thm_GlobalTheory_Honda_TwistedDivision_norm_pow_apply
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_Honda_TwistedDivision_step_zero
import Theorems.hex_1e.hex_a8.Thm_GlobalTheory_Honda_TwistedDivision_step_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.TwistedDivision
variable {K : Type} [NormedField K]
variable (τ : K →+* K) (hτ : ∀ x, ‖τ x‖ = ‖x‖) (π : K) (c : ℕ → K) (hc0 : ‖c 0‖ = 1) (hc : ∀ i, ‖c i‖ ≤ 1)
include hτ hc0
include hc
namespace GlobalTheory.Honda.TwistedDivision
theorem _root_.solution [IsUltrametricDist K] (hπ : ‖π‖ ≤ 1) (t : ℕ → K) (ht : ∀ j, ‖t j‖ ≤ 1) (m : ℕ) : ‖step τ π c t m‖ ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [step_zero]
    | succ m =>
      rw [step_succ, norm_div, norm_pow_apply τ hτ, hc0, div_one]
      refine (norm_sub_le_max_of_ultrametric_field _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_one₀ hπ (norm_nonneg _) (ht _)
      · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => ?_
        rw [norm_mul, norm_pow_apply τ hτ]
        exact mul_le_one₀ (ih i (Finset.mem_range.1 hi)) (norm_nonneg _) (hc _)
end GlobalTheory.Honda.TwistedDivision
