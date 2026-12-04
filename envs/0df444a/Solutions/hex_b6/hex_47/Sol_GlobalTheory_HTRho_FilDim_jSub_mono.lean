-- Prove2me | solution 1 for GlobalTheory.HTRho.FilDim.jSub_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:36:49.044566+00:00
-- url     : https://prove2.me/submissions/6e01e8dc-9a30-4b86-b7e0-dfb74f13e330

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.FilDim
variable {k H O C : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]
namespace GlobalTheory.HTRho.FilDim
theorem _root_.solution {ι : Type*} (σ : O →+* Module.End k H) (χ : ι → C →+* k) {X Y : Submodule k H}
    (h : X ≤ Y) : jSub σ χ X ≤ jSub σ χ Y := by
  refine Submodule.span_mono ?_
  rintro _ ⟨r, lam, c, x, hx, hc, rfl⟩
  exact ⟨r, lam, c, x, h hx, hc, rfl⟩
end GlobalTheory.HTRho.FilDim
