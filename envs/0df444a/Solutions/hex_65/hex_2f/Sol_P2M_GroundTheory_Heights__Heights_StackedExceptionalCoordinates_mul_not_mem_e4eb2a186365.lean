-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mul_not_mem_e4eb2a186365
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:02.345137+00:00
-- url     : https://prove2.me/submissions/c54b8fbd-7b4c-49f2-823f-a6edc1380c39

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
import Theorems.hex_66.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_mul_not_mem_6205dfac80ae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution {𝔪 : Ideal (𝓞 K)} (hmax : 𝔪.IsMaximal) {π : 𝓞 K} (hπ : π ∈ 𝔪) (hπ2 : π ∉ 𝔪 ^ 2) {u : K}
    (hint : ∀ m ∈ 𝔪, algebraMap (𝓞 K) K m * u ∈ (algebraMap (𝓞 K) K).range)
    (hu : u ∉ (algebraMap (𝓞 K) K).range) :
    ∀ c : 𝓞 K, algebraMap (𝓞 K) K c = algebraMap (𝓞 K) K π * u → c ∉ 𝔪 := by
  intro c hc hc𝔪
  obtain ⟨m, hm, β, hβ, hβ𝔪⟩ := exists_mul_not_mem hmax hint hu
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨β', hβ'B, hβ'𝔪⟩ : ∃ β' ∈ B, β' ∉ 𝔪 := by
    by_contra! h
    apply hπ2
    have h1 : Ideal.span {π} ≤ 𝔪 ^ 2 := by
      rw [hB, sq]
      exact Ideal.mul_mono_right h
    exact h1 (Ideal.mem_span_singleton_self π)
  have hmβ : m * β' ∈ Ideal.span {π} := by
    rw [hB]
    exact Ideal.mul_mem_mul hm hβ'B
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmβ
  have h1 : β' * β = r * c := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have h2 := congrArg (algebraMap (𝓞 K) K) hr
    simp only [map_mul] at h2 ⊢
    linear_combination (-algebraMap (𝓞 K) K β') * hβ - algebraMap (𝓞 K) K r * hc - u * h2
  have h2 : β' * β ∈ 𝔪 := h1 ▸ 𝔪.mul_mem_left r hc𝔪
  rcases hmax.isPrime.mem_or_mem h2 with h | h
  exacts [hβ'𝔪 h, hβ𝔪 h]
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
