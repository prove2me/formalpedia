-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:36:28.514617+00:00
-- url     : https://prove2.me/submissions/e65e78a8-4bda-4e18-8742-25e35b0aa8e3

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Theorems.hex_bb.hex_64.Thm_GlobalTheory_LevNorm_PlaceSys_pO_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (Q : P) : ∃ ρ : Z.O Q →+* k Q, Function.Surjective ρ ∧ ∀ s, ρ (Z.pO Q s) = r Q s := by
  have hk : RingHom.ker (Z.pO Q) ≤ RingHom.ker (r Q) := fun s hs => by
    have h0 : Z.p Q s = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hs)
    rw [RingHom.mem_ker, Z.r_ker, h0, map_zero]
    exact zero_lt_one
  refine ⟨(Z.pO Q).liftOfSurjective (Z.pO_surj Q) ⟨r Q, hk⟩, fun y => ?_, fun s => RingHom.liftOfSurjective_comp_apply _ _ _ _⟩
  obtain ⟨s, rfl⟩ := Z.r_surj Q y
  exact ⟨Z.pO Q s, RingHom.liftOfSurjective_comp_apply _ _ _ _⟩
end GlobalTheory.LevNorm.PlaceSys
