-- Prove2me | solution 1 for GlobalTheory.Chamber.NonProp.nonprop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:53.678937+00:00
-- url     : https://prove2.me/submissions/78b17c8c-5e03-4c6b-b948-27484adb1b05

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
import Theorems.hex_52.hex_88.Thm_GlobalTheory_Chamber_NonProp_inner_wt_of_mem
import Theorems.hex_38.hex_e9.Thm_GlobalTheory_Chamber_NonProp_pr_mem
import Theorems.hex_88.hex_a3.Thm_GlobalTheory_Chamber_NonProp_vec_mem
import Theorems.hex_56.hex_32.Thm_GlobalTheory_Chamber_NonProp_inner_wt_vec
import Theorems.hex_8d.hex_9f.Thm_GlobalTheory_Chamber_NonProp_rt_mem
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_Chamber_IsPar_wt_ne_zero
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}
namespace GlobalTheory.Chamber.NonProp
theorem _root_.solution : ∀ {k : ℕ} {Q S : Finset (SV k)}, IsPar Q → S ⊆ Q →
  (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → ∀ r : ℝ, rt S v' ≠ r • rt S v) ∧
  (∀ v ∈ Q \ S, ∀ v' ∈ Q \ S, v ≠ v' → ∀ r : ℝ, wt S v' ≠ r • wt S v) ∧
  (∀ v ∈ Q \ S, ∀ v' ∈ S, ∀ r : ℝ, rt S v' ≠ r • wt S v ∧ wt S v ≠ r • rt S v') := by
  intro k Q S hQ hSQ
  have hS : IsPar S := hQ.mono hSQ
  have rt_ne : ∀ v ∈ S, rt S v ≠ 0 := fun v hv =>
    hS.wt_ne_zero (Finset.erase_subset v S) (by simp [hv])
  refine ⟨?_, ?_, ?_⟩
  · intro v hv v' hv' hne r e
    have h1 : ⟪rt S v', vec v'⟫_ℝ = ‖rt S v'‖ ^ 2 := inner_wt_vec _ _
    have h2 : ⟪rt S v, vec v'⟫_ℝ = 0 :=
      inner_wt_of_mem v (vec_mem (Finset.mem_erase.2 ⟨fun h => hne h.symm, hv'⟩))
    have h3 : ⟪rt S v', vec v'⟫_ℝ = 0 := by rw [e, real_inner_smul_left, h2, mul_zero]
    rw [h3] at h1
    have : 0 < ‖rt S v'‖ := norm_pos_iff.2 (rt_ne v' hv')
    nlinarith [h1]
  · intro v hv v' hv' hne r e
    rw [Finset.mem_sdiff] at hv hv'
    apply hQ.vec_notMem hv'.1
    have hsub : insert v S ⊆ Q.erase v' := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_erase.2 ⟨hne, hv.1⟩
      · exact Finset.mem_erase.2 ⟨fun h => hv'.2 (h ▸ hx), hSQ hx⟩
    apply vecSpan_mono hsub
    have hv'eq : vec v' = wt S v' + pr S (vec v') := by simp [wt]
    rw [hv'eq, e]
    refine add_mem (Submodule.smul_mem _ _ (sub_mem (vec_mem (Finset.mem_insert_self _ _)) ?_)) ?_
    · exact vecSpan_mono (Finset.subset_insert _ _) (pr_mem _ _)
    · exact vecSpan_mono (Finset.subset_insert _ _) (pr_mem _ _)
  · intro v hv v' hv' r
    have wne : wt S v ≠ 0 := hQ.wt_ne_zero hSQ hv
    have h0 : ⟪wt S v, rt S v'⟫_ℝ = 0 := inner_wt_of_mem v (rt_mem hv')
    refine ⟨fun e => rt_ne v' hv' ?_, fun e => wne ?_⟩
    · have := congrArg (fun x => ⟪x, rt S v'⟫_ℝ) e
      simp only [real_inner_smul_left, h0, mul_zero] at this
      exact inner_self_eq_zero.1 this
    · have := congrArg (fun x => ⟪wt S v, x⟫_ℝ) e
      simp only [real_inner_smul_right, h0, mul_zero] at this
      exact inner_self_eq_zero.1 this
end GlobalTheory.Chamber.NonProp
