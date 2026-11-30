-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.image_weights_in_root_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:44:40.679552+00:00
-- url     : https://prove2.me/submissions/9968bb0e-4a25-47f1-bb40-0a49c6b1370d

import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_42.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsCommutingProjectionImage
import Theorems.hex_85.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eigenspace_K_finite
import Theorems.hex_24.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_highest_weight_lift_pi
import Theorems.hex_55.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_euler_eigenspace_iff
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary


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
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E) (hVfd : FiniteDimensional ℂ V)
    (hVk : IsKStableSub ε E V)
    (hφ : ∀ (a b : Fin n) (f : Fin n → M), (∀ c, f c ∈ genSub E V) → φ (tensVd E a b f) = EN a b (φ f))
    {Λ : Fin n → ℝ}
    (hK2 : ∀ (μ : Fin n → ℝ) (f : Fin n → M), f ∈ Xs (eeVd E) (genSub E V) θ → f ≠ 0 →
      IsKHWVec ε (tensVd E) μ f → InRootCone (μ - Λ))
    {μ : Fin n → ℝ} {y : N} (hy : y ∈ (Xs (eeVd E) (genSub E V) θ).map φ) (hy0 : y ≠ 0)
    (hμ : IsKHWVec ε EN μ y) : InRootCone (μ - Λ) := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨S, hSX, hfd, hSk, hxS⟩ := eigenspace_K_finite hE hVfd hVk hx
  obtain ⟨x1, hx1S, hkhw, hfx⟩ := exists_highest_weight_lift_pi (isKUnitary_of_isInfUnitary hU) φ hfd hSk
    (fun a b _ z hz => hφ a b z (mem_euler_eigenspace_iff.1 (hSX hz)).1) hxS hμ
  have hx10 : x1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfx
    exact hy0 hfx.symm
  exact hK2 μ x1 (hSX hx1S) hx10 hkhw
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
