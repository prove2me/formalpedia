-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.mem_imgLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:03.62838+00:00
-- url     : https://prove2.me/submissions/27b49738-2f26-4b61-b043-0a2f7b42e392

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_3a.hex_92.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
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
variable {ι : Type} [Fintype ι] {V V₁ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (g : W ≃ₗ[ℂ] W) (M : AddSubgroup W) (x : W) :
    x ∈ imgLat (g : W →ₗ[ℂ] W) M ↔ g.symm x ∈ M := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show g.symm (g y) ∈ M
    rw [LinearEquiv.symm_apply_apply]; exact hy
  · intro h
    exact ⟨g.symm x, h, g.apply_symm_apply x⟩
end Formalism.L2.PairingIndexBounds.Eq.J
