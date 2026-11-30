-- Prove2me | solution 1 for GlobalTheory.Diag.PG.oneScaleDatum_relabelRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:36:29.19406+00:00
-- url     : https://prove2.me/submissions/92ff0e3a-b169-4cbc-8ec9-b2419122d315

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Theorems.hex_54.hex_9d.Thm_GlobalTheory_Diag_PG_oneScale_relabelRec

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
theorem _root_.solution {x eps eta : ℝ} {J : ℕ} :
    OneScaleDatum (relabelRec D Lw h) x eps eta J ↔ OneScaleDatum D x eps eta J :=
  ⟨fun G => ⟨oneScale_relabelRec.1 G.1, ⟨G.2.1, G.2.2, G.2.3⟩, G.3, G.4, G.5⟩,
    fun G => ⟨oneScale_relabelRec.2 G.1, ⟨G.2.1, G.2.2, G.2.3⟩, G.3, G.4, G.5⟩⟩
end GlobalTheory.Diag.PG
