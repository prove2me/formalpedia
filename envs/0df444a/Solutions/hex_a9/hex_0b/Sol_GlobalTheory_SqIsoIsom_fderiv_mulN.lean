-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.fderiv_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:24.02827+00:00
-- url     : https://prove2.me/submissions/669f24bb-fed3-4cf9-b224-3a616a047a5a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Theorems.hex_10.hex_99.Thm_GlobalTheory_SqIsoIsom_mulN_eq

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
theorem _root_.solution (n : ℤ) (P : Pt E g) : fderiv ℝ (mulN n : Pt E g → Pt E g) P = mulL n := by
  rw [mulN_eq]; exact (mulL (E := E) (g := g) n).hasFDerivAt.fderiv
end GlobalTheory.SqIsoIsom
