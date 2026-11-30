-- Prove2me | solution 1 for GlobalTheory.ResGlue.red_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:22.022609+00:00
-- url     : https://prove2.me/submissions/631f6ad9-7379-44b7-bb2c-410b36857634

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
theorem _root_.solution {S : Subring A} {ϖ s : A} (hϖ : ϖ ∈ S) (hs : s ∈ S) : red S ϖ (ϖ * s) = 0 := by
  rw [red_mem (mul_mem hϖ hs), Ideal.Quotient.eq_zero_iff_mem]
  have e : (⟨ϖ * s, mul_mem hϖ hs⟩ : S) = ⟨ϖ, hϖ⟩ * ⟨s, hs⟩ := rfl
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end GlobalTheory.ResGlue
