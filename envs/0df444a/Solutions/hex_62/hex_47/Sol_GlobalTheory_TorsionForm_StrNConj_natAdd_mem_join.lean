-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.natAdd_mem_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:57:59.125669+00:00
-- url     : https://prove2.me/submissions/d14a48f3-c973-4d8e-b46a-9f4aad17f236

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {m g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (S : Finset (Fin m)) (I : Finset (Fin g)) (j : Fin g) :
    Fin.natAdd m j ∈ join S I ↔ j ∈ I := by
  simp [join, Fin.ext_iff]
  constructor
  · rintro (⟨a, ha, e⟩ | ⟨a, ha, e⟩)
    · omega
    · rwa [show a = j from Fin.ext (by omega)] at ha
  · intro h; exact Or.inr ⟨j, h, rfl⟩
end GlobalTheory.TorsionForm.StrNConj
