-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_mul_not_mem_6205dfac80ae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:18.599879+00:00
-- url     : https://prove2.me/submissions/234b5dac-771d-4897-899f-1a685cd3b107

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords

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
theorem _root_.solution {𝔪 : Ideal (𝓞 K)} (hmax : 𝔪.IsMaximal) {u : K}
    (hint : ∀ m ∈ 𝔪, algebraMap (𝓞 K) K m * u ∈ (algebraMap (𝓞 K) K).range)
    (hu : u ∉ (algebraMap (𝓞 K) K).range) :
    ∃ m ∈ 𝔪, ∃ β : 𝓞 K, algebraMap (𝓞 K) K m * u = algebraMap (𝓞 K) K β ∧ β ∉ 𝔪 := by
  have hbot : 𝔪 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)
  by_contra hcon
  push Not at hcon
  let M : Submodule (𝓞 K) K := Submodule.map (Algebra.linearMap (𝓞 K) K) 𝔪
  have hint' : IsIntegral (𝓞 K) u := by
    refine isIntegral_of_smul_mem_submodule M ?_ ?_ u ?_
    · rw [Submodule.ne_bot_iff]
      obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
      simpa using hm0
    · exact Submodule.FG.map _ (IsNoetherian.noetherian _)
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨β, hβ⟩ := hint m hm
      refine ⟨β, hcon m hm β hβ.symm, ?_⟩
      rw [Algebra.linearMap_apply, hβ, smul_eq_mul, mul_comm]
      rfl
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint'
  exact hu ⟨w, hw⟩
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
