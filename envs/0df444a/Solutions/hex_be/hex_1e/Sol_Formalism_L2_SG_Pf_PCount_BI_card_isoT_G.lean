-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.BI.card_isoT_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:10:08.848139+00:00
-- url     : https://prove2.me/submissions/627ed660-da44-4cdd-86d3-2cbc26042df9

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Theorems.hex_57.hex_05.Thm_P2M_Formalism_L2_SG_Pf_PCount_BI_F__injective_47b7a8c3f1de
import Theorems.hex_eb.hex_f4.Thm_P2M_Formalism_L2_SG_Pf_PCount_BI_F__surjective_db7dce2c07cd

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
theorem _root_.solution :
    Nat.card (IsoT R β₁ β₂ α₁ α₂) =
      Nat.card (IsoT R (eG α₁ β₁ u hb₁) (eG α₂ β₂ u hb₂) (lamG α₁ β₁ u hb₁ hu) (lamG α₂ β₂ u hb₂ hu)) :=
  Nat.card_congr (Equiv.ofBijective _
    ⟨Fψ_injective hu hb₁ hb₂, Fψ_surjective hu hb₁ hb₂⟩)
end Formalism.L2.SG.Pf.PCount.BI
