-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.latA_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:11:32.263438+00:00
-- url     : https://prove2.me/submissions/bea08f7b-65fe-4c26-b4b6-09a08f591561

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Definitions.hex_5e.hex_53.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_CardSmulMem
import Theorems.hex_c2.hex_3e.Thm_Formalism_L2_PairingIndexBounds_Eq_J_comm_symm
import Theorems.hex_4e.hex_e4.Thm_Formalism_L2_PairingIndexBounds_Eq_J_comm_cay
import Theorems.hex_9d.hex_a8.Thm_Formalism_FrobeniusOrbits_Principal_comm_symm
import Theorems.hex_7d.hex_16.Thm_Formalism_L2_PairingIndexBounds_Eq_J_mem_imgLat_iff
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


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
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {Λ : AddSubgroup V} {α : V → ℂ} {δ Ae : V ≃ₗ[ℂ] V}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (hA : ∀ x, Ae x = x - δ.symm x) (g : V →ₗ[ℂ] V) (hΛ : ∀ x ∈ Λ, g x ∈ Λ)
    (h : ∀ x, g (δ x) = δ (g x)) {y : V} (hy : y ∈ latA Λ δ Ae) : g y ∈ latA Λ δ Ae := by
  unfold latA at hy ⊢
  rw [mem_imgLat_iff, AddSubgroup.mem_inf, mem_imgLat_iff] at hy ⊢
  rw [← comm_symm g Ae (comm_cay hA g h), ← comm_symm g δ h]
  exact ⟨hΛ _ hy.1, hΛ _ hy.2⟩
end Formalism.L2.PairingIndexBounds.Eq.J
