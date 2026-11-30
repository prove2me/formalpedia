-- Prove2me | solution 1 for LateralTheory.E.PartAPf.one_mem_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:13.018278+00:00
-- url     : https://prove2.me/submissions/14954deb-727a-4489-92de-a9cd8163f403

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_67.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_PartAPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.PartAPf
variable {B : Type} [CommRing B]
namespace LateralTheory.E.PartAPf
theorem _root_.solution (I : Ideal B) {e : B ⧸ I} {u : B} (hu : Ideal.Quotient.mk I u = e) (he : IsIdempotentElem e) :
    u ∈ S I e := ⟨1, by rw [hu, mul_one, he.eq]⟩
end LateralTheory.E.PartAPf
