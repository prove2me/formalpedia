-- Prove2me | solution 2 for GlobalTheory.T.pseudoUnitary_offDiag_norm_sq_zero_iff_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:38.460994+00:00
-- url     : https://prove2.me/submissions/8827cc5f-46b6-4b21-b607-90d9705490b9

import Mathlib
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompactStatement
import Theorems.hex_2b.hex_cf.Thm_GlobalTheory_offDiag_zero_iff_mem_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (g : UJ ε), ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM g) z.1.1 z.1.2‖ ^ 2 = 0 ↔ g ∈ KG ε := by
  first | exact @GlobalTheory.offDiag_zero_iff_mem_K | exact GlobalTheory.offDiag_zero_iff_mem_K | (intros; apply GlobalTheory.offDiag_zero_iff_mem_K <;> assumption)
end _root_.GlobalTheory.T
