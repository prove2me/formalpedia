-- Prove2me | solution 1 for GlobalTheory.AugCore.stable_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:30:36.882104+00:00
-- url     : https://prove2.me/submissions/8a822c9d-8a7e-40d6-b48b-f4a43cde51a0

import Mathlib
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationSpanEqIdOnIrreducibleStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AugCore
variable {K : Type} [Field K] {Γ : Type} [Group Γ] {m : ℕ}
namespace GlobalTheory.AugCore
theorem _root_.solution (S : Γ →* Matrix (Fin m) (Fin m) K) {L P : Submodule K (Fin m → K)}
    (hL : Stable S L) (hP : Stable S P) : Stable S (L ⊓ P) :=
  fun g v hv => ⟨hL g v hv.1, hP g v hv.2⟩
end GlobalTheory.AugCore
