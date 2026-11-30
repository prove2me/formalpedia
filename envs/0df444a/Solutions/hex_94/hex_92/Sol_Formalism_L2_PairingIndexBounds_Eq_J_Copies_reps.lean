-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.Copies.reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:09:41.205129+00:00
-- url     : https://prove2.me/submissions/0faf6ab7-0924-4ccc-86d5-a2890668fc6e

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_3a.hex_92.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
import Theorems.hex_22.hex_df.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_mem_latA
import Theorems.hex_7a.hex_fe.Thm_Formalism_L2_PairingIndexBounds_Eq_J_mem_prodReps
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e8.hex_20.Thm_Formalism_L2_Th1_H_mem_latA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {ι : Type} [Fintype ι] {V V₁ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
variable {e : V ≃ₗ[ℂ] (ι → V₁)} {H : Sesq V} {H₁ : Sesq V₁} {α : V → ℂ} {α₁ : V₁ → ℂ}
  {Λ : AddSubgroup V} {Λ₁ : AddSubgroup V₁} {δ Ae : V ≃ₗ[ℂ] V} {δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁}
namespace Formalism.L2.PairingIndexBounds.Eq.J
namespace Copies
theorem _root_.solution (c : Copies e H H₁ α α₁ Λ Λ₁ δ Ae δ₁ Ae₁) {S₁ : Finset V₁}
    (hS : IsReps (latA Λ₁ δ₁ Ae₁) Λ₁ S₁) : IsReps (latA Λ δ Ae) Λ (prodReps e S₁) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (c.lat x).2 fun i => h1 _ ((mem_prodReps S₁ x).1 hx i)
  · intro x hx y hy hxy
    apply e.injective
    funext i
    refine h2 _ ((mem_prodReps S₁ x).1 hx i) _ ((mem_prodReps S₁ y).1 hy i) ?_
    have := (c.mem_latA (x - y)).1 hxy i
    rwa [map_sub] at this
  · intro y hy
    have hy' := (c.lat y).1 hy
    choose s hs hs' using fun i => h3 (e y i) (hy' i)
    refine ⟨e.symm s, (mem_prodReps S₁ _).2 fun i => by rw [LinearEquiv.apply_symm_apply]; exact hs i, ?_⟩
    refine (c.mem_latA _).2 fun i => ?_
    rw [map_sub, LinearEquiv.apply_symm_apply]
    exact hs' i
end Copies
end Formalism.L2.PairingIndexBounds.Eq.J
