-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.eigenspace_K_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:45.824517+00:00
-- url     : https://prove2.me/submissions/b683ca40-036d-4316-9228-ed4ccadfb642

import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
import Theorems.hex_1a.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_pi_submodule_finiteDimensional
import Theorems.hex_bb.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_euler_eigenspace_stable_under_action
import Theorems.hex_e9.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generated_submodule_stable_under_action
import Theorems.hex_55.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_euler_eigenspace_iff
import Theorems.hex_ae.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_pi_submodule_iff
import Theorems.hex_b8.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_tensor_dual_action_apply_component
import Theorems.hex_fd.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_exists_layer_of_mem_genSub
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
  {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] {EN : Fin n → Fin n → Module.End ℂ N}
  {φ : (Fin n → M) →ₗ[ℂ] N} {θ : ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (hE : IsGlRep E) (hVfd : FiniteDimensional ℂ V) (hVk : IsKStableSub ε E V)
    {x : Fin n → M} (hx : x ∈ Xs (eeVd E) (genSub E V) θ) :
    ∃ S : Submodule ℂ (Fin n → M), S ≤ Xs (eeVd E) (genSub E V) θ ∧ FiniteDimensional ℂ S ∧
      IsKStableSub ε (tensVd E) S ∧ x ∈ S := by
  classical
  have hxg := (mem_euler_eigenspace_iff.1 hx).1
  have hGs : ∀ a b, ∀ v ∈ genSub E V, E a b v ∈ genSub E V := fun a b v hv => generated_submodule_stable_under_action V a b hv
  choose m hm using fun c => exists_layer_of_mem_genSub hE hVk (hxg c)
  set K := Finset.univ.sup m
  have hxK : ∀ c, x c ∈ layer ε E V K := fun c => layer_mono (Finset.le_sup (mem_univ c)) (hm c)
  have hfdL : FiniteDimensional ℂ (layer ε E V K) := finiteDimensional_layer hVfd K
  have hLk := layer_kStable hE hVk K
  have := pi_submodule_finiteDimensional (n := n) (layer ε E V K)
  refine ⟨Submodule.pi Set.univ (fun _ => layer ε E V K) ⊓ Xs (eeVd E) (genSub E V) θ, inf_le_right,
    Submodule.finiteDimensional_of_le inf_le_left, ?_, ⟨mem_pi_submodule_iff.2 hxK, hx⟩⟩
  intro a b hab f hf
  refine ⟨mem_pi_submodule_iff.2 fun c => ?_, euler_eigenspace_stable_under_action hE hGs a b hf.2⟩
  rw [tensor_dual_action_apply_component]
  refine sub_mem (hLk a b hab _ (mem_pi_submodule_iff.1 hf.1 c)) ?_
  split_ifs
  · exact mem_pi_submodule_iff.1 hf.1 a
  · exact zero_mem _
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
