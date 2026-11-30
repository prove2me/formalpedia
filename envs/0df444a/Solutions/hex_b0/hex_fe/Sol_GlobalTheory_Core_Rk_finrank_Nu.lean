-- Prove2me | solution 1 for GlobalTheory.Core.Rk.finrank_Nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:02:56.234597+00:00
-- url     : https://prove2.me/submissions/1c661fbb-288f-43e7-a6d6-0c006497bf55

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
theorem _root_.solution : finrank D.what₂.LL (D.div.Nu u).V = dU D u := by
  rw [finrank_eq_card_basis (D.div.Nu u).b]
  exact (finrank_eq_card_basis (basN D u)).symm
end GlobalTheory.Core.Rk
