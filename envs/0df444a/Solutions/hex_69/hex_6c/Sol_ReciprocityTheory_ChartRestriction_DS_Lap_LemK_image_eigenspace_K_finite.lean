-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.image_eigenspace_K_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:18.463174+00:00
-- url     : https://prove2.me/submissions/790df13e-1d73-4b25-ba48-8be86713d77d

import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
import Theorems.hex_85.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eigenspace_K_finite
import Theorems.hex_55.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_euler_eigenspace_iff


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
    (hφ : ∀ (a b : Fin n) (f : Fin n → M), (∀ c, f c ∈ genSub E V) → φ (tensVd E a b f) = EN a b (φ f))
    {y : N} (hy : y ∈ (Xs (eeVd E) (genSub E V) θ).map φ) :
    ∃ T : Submodule ℂ N, T ≤ (Xs (eeVd E) (genSub E V) θ).map φ ∧ FiniteDimensional ℂ T ∧
      IsKStableSub ε EN T ∧ y ∈ T := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨S, hSX, hfd, hSk, hxS⟩ := eigenspace_K_finite hE hVfd hVk hx
  refine ⟨S.map φ, Submodule.map_mono hSX, inferInstance, ?_, Submodule.mem_map_of_mem hxS⟩
  intro a b hab v hv
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hv
  rw [← hφ a b f (mem_euler_eigenspace_iff.1 (hSX hf)).1]
  exact Submodule.mem_map_of_mem (hSk a b hab f hf)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
