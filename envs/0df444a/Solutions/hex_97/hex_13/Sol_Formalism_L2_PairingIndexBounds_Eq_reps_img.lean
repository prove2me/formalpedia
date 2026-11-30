-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.reps_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:36.19612+00:00
-- url     : https://prove2.me/submissions/f5c6a89a-53c8-4031-b785-01d415dc2fa4

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (δ : V ≃ₗ[ℂ] V)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {Λ₁ Λ₂ : AddSubgroup V} {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) :
    IsReps (imgLat (δ : V →ₗ[ℂ] V) Λ₁) (imgLat (δ : V →ₗ[ℂ] V) Λ₂) (S.image δ) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨s, h1 s hs, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨u, hu, hu'⟩ := hxy
    have e : u = s - t := δ.injective (by rw [map_sub]; exact hu')
    rw [h2 s hs t ht (e ▸ hu)]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs, hus⟩ := h3 u hu
    refine ⟨δ s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ⟨u - s, hus, ?_⟩⟩
    show δ (u - s) = δ u - δ s
    rw [map_sub]
end Formalism.L2.PairingIndexBounds.Eq
