-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_PCount_BI_F__injective_47b7a8c3f1de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:56.414804+00:00
-- url     : https://prove2.me/submissions/91624f55-d7f7-4998-bf3e-f318d84c7ae4

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Theorems.hex_01.hex_bd.Thm_P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {C₁ C₂ : Type} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  {α₁ : C₁ →ₗ[R] Qt R} {α₂ : C₂ →ₗ[R] Qt R} {β₁ : C₁} {β₂ : C₂} {u : E} (hu : IsUnit u)
  (hb₁ : α₁ β₁ + (Rs R).mkQ u = 0) (hb₂ : α₂ β₂ + (Rs R).mkQ u = 0)
namespace Formalism.L2.SG.Pf.PCount.BI
theorem _root_.solution : Function.Injective (Fψ hu hb₁ hb₂) := by
  intro φ φ' h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro c
  have h1 : (Submodule.Quotient.mk (PhiN φ.1 φ.2.2 (liftN α₁ c)) : CG α₂ β₂ u hb₂) =
      Submodule.Quotient.mk (PhiN φ'.1 φ'.2.2 (liftN α₁ c)) := by
    rw [← Fψ_mk hu hb₁ hb₂ φ, ← Fψ_mk hu hb₁ hb₂ φ', h]
  have h2 := uniq_N hu h1 (by simp only [PhiN_apply])
  have h3 : ((PhiN φ.1 φ.2.2 (liftN α₁ c) : NF α₂) : C₂ × E).1 =
      ((PhiN φ'.1 φ'.2.2 (liftN α₁ c) : NF α₂) : C₂ × E).1 := by
    rw [h2]
  rw [PhiN_apply, PhiN_apply] at h3
  exact h3
end Formalism.L2.SG.Pf.PCount.BI
