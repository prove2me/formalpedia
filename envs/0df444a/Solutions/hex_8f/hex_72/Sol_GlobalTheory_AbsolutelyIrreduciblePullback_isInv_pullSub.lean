-- Prove2me | solution 1 for GlobalTheory.AbsolutelyIrreduciblePullback.isInv_pullSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:03:17.005403+00:00
-- url     : https://prove2.me/submissions/9cffda45-6555-4b9c-a647-543e47d2ef6d

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
import Theorems.hex_e0.hex_c0.Thm_GlobalTheory_AbsolutelyIrreduciblePullback_mem_pullSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbsolutelyIrreduciblePullback
open Formalism.MainNotions.N
namespace GlobalTheory.AbsolutelyIrreduciblePullback
theorem _root_.solution {Γ : Type} [Group Γ] {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (W : Submodule L (Fin n → L)) (hW : IsInv (mapRep f ρ) W) :
    IsInv ρ (pullSub f W) := by
  intro g v hv
  rw [mem_pullSub] at hv ⊢
  have heq : f ∘ ((ρ g : Matrix (Fin n) (Fin n) K).mulVec v) =
      ((mapRep f ρ g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).mulVec (f ∘ v) := by
    funext i
    exact RingHom.map_mulVec f _ v i
  rw [heq]
  exact hW g (f ∘ v) hv
end GlobalTheory.AbsolutelyIrreduciblePullback
