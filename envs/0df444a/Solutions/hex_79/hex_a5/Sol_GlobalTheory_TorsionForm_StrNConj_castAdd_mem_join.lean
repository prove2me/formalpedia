-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.castAdd_mem_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:57:51.947477+00:00
-- url     : https://prove2.me/submissions/e134dcfd-f9e2-40e9-9808-dcf72cbc02e4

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
theorem _root_.solution (S : Finset (Fin m)) (I : Finset (Fin g)) (s : Fin m) :
    Fin.castAdd g s ∈ join S I ↔ s ∈ S := by
  simp [join, Fin.ext_iff]
  constructor
  · rintro (⟨a, ha, e⟩ | ⟨a, ha, e⟩)
    · rwa [show a = s from Fin.ext e] at ha
    · omega
  · intro h; exact Or.inl ⟨s, h, rfl⟩
end GlobalTheory.TorsionForm.StrNConj
