-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.pO_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:05:06.906335+00:00
-- url     : https://prove2.me/submissions/b2206b1d-65b8-4e28-839d-47c2fe565101

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Theorems.hex_3f.hex_5d.Thm_GlobalTheory_LevNorm_PlaceSys_exists_single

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
theorem _root_.solution (Q : P) : Function.Surjective (Z.pO Q) := fun x => by
  obtain ⟨a, h1, h2⟩ := Z.exists_single Q x
  refine ⟨⟨a, (Z.int _).2 fun Q' => ?_⟩, Subtype.ext h1⟩
  by_cases h' : Q' = Q
  · subst h'; rw [h1]; exact x.2
  · rw [h2 Q' h']; exact zero_mem _
end GlobalTheory.LevNorm.PlaceSys
