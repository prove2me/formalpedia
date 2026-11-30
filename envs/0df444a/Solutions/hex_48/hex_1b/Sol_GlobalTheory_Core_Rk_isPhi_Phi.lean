-- Prove2me | solution 1 for GlobalTheory.Core.Rk.isPhi_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:25:10.197143+00:00
-- url     : https://prove2.me/submissions/1fc79f5c-4b8f-44a9-841a-7c79e5e1a831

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
theorem _root_.solution (h : PhiRat D Am u) : IsPhi D Am u (Phi D Am u) := by
  unfold Phi; rw [dif_pos h]; exact h.choose_spec
end GlobalTheory.Core.Rk
