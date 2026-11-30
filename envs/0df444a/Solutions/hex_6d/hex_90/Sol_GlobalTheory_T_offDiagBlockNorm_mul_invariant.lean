-- Prove2me | solution 1 for GlobalTheory.T.offDiagBlockNorm_mul_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:07.778902+00:00
-- url     : https://prove2.me/submissions/09c250bb-cb0e-4c3b-aaf7-b8171707da7d

import Mathlib
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_5d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInvStatement
import Theorems.hex_df.hex_46.Thm_GlobalTheory_offDiagBlockNorm_cont_inv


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
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool), (Continuous fun g : UJ ε => ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM g) z.1.1 z.1.2‖ ^ 2) ∧ ∀ (k k' : KG ε) (g : UJ ε), ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM ((k : UJ ε) * g * (k' : UJ ε))) z.1.1 z.1.2‖ ^ 2 = ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM g) z.1.1 z.1.2‖ ^ 2 := by
  first | exact @GlobalTheory.offDiagBlockNorm_cont_inv | exact GlobalTheory.offDiagBlockNorm_cont_inv | (intros; apply GlobalTheory.offDiagBlockNorm_cont_inv <;> assumption)
end _root_.GlobalTheory.T
