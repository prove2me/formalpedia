-- Prove2me | solution 1 for GlobalTheory.Diag.PG.exists_labels_relabelRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:06.853114+00:00
-- url     : https://prove2.me/submissions/a3234cec-605a-40ed-94fd-a5108c5f4a33

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Theorems.hex_8f.hex_c4.Thm_GlobalTheory_Diag_PG_exists_deadLabels
import Theorems.hex_63.hex_6c.Thm_GlobalTheory_Diag_PG_labels_iff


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
theorem _root_.solution {x eps CG : ℝ} (L : LiveLabels D x eps CG) :
    ∃ (Lw : ℕ) (h : 2 ≤ Lw), Labels (relabelRec D Lw h) x eps CG := by
  obtain ⟨Lw, h, hd⟩ := exists_deadLabels D.host
  exact ⟨Lw, h, (labels_iff _ _ _ _).2 ⟨hd, L.1, L.2, L.3⟩⟩
end GlobalTheory.Diag.PG
