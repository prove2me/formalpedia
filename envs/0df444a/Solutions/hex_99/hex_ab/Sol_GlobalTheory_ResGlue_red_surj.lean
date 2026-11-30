-- Prove2me | solution 1 for GlobalTheory.ResGlue.red_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:27.185307+00:00
-- url     : https://prove2.me/submissions/ac5fe47c-8868-478d-85fd-5db8437d9048

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.ResGlue
variable {A : Type} [CommRing A]
namespace GlobalTheory.ResGlue
theorem _root_.solution (S : Subring A) (ϖ : A) (x : Res S ϖ) : ∃ s ∈ S, x = red S ϖ s := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨s, hs, (red_mem hs).symm⟩
end GlobalTheory.ResGlue
