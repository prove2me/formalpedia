-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.mulN_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:16.22126+00:00
-- url     : https://prove2.me/submissions/d9d604f2-b05b-46a0-830d-188f27332609

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Theorems.hex_8a.hex_b4.Thm_GlobalTheory_SqIsoIsom_per_zsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SqIsoIsom
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (n : ℤ) (l : Fl g) (P : Pt E g) :
    mulN n (transl τ l P) = transl τ (n • l) (mulN n P) := by
  simp only [mulN, transl, per_zsmul, smul_add]
end GlobalTheory.SqIsoIsom
