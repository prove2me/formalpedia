-- Prove2me | solution 1 for GlobalTheory.Diag.PG.nodes_relabelRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:12:09.366915+00:00
-- url     : https://prove2.me/submissions/e8f12279-ebfd-4e11-91c2-912fc8c4fcab

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable {D : D7} {Lw : ℕ} {h : 2 ≤ Lw}
namespace GlobalTheory.Diag.PG
theorem _root_.solution {x eps : ℝ} : Nodes (relabelRec D Lw h) x eps ↔ Nodes D x eps :=
  ⟨fun G => ⟨G.1, G.2, G.3⟩, fun G => ⟨G.1, G.2, G.3⟩⟩
end GlobalTheory.Diag.PG
