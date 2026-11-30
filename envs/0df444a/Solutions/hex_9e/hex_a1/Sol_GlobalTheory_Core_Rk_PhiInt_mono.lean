-- Prove2me | solution 1 for GlobalTheory.Core.Rk.PhiInt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:32:51.035181+00:00
-- url     : https://prove2.me/submissions/e945b1ec-5614-4298-aefa-e3c5c331d4bb

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace PhiInt
theorem _root_.solution {N N' : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V} (h : PhiInt D Am u N) (hle : N' ≤ N) :
    PhiInt D Am u N' := ⟨h.1, fun x hx => h.2 x (hle hx)⟩
end PhiInt
end GlobalTheory.Core.Rk
