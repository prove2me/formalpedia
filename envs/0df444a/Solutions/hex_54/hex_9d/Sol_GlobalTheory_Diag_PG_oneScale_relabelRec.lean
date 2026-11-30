-- Prove2me | solution 1 for GlobalTheory.Diag.PG.oneScale_relabelRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:12:05.556102+00:00
-- url     : https://prove2.me/submissions/4de85c9d-f7df-474c-8941-1901531248ba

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
theorem _root_.solution {x eps eta : ℝ} : OneScale (relabelRec D Lw h) x eps eta ↔ OneScale D x eps eta :=
  ⟨fun G => ⟨G.1, G.2, G.3, G.4⟩, fun G => ⟨G.1, G.2, G.3, G.4⟩⟩
end GlobalTheory.Diag.PG
