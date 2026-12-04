-- Prove2me | solution 1 for GlobalTheory.T.whittakerBumpArchimedeanFactor_contDiffOn_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:02:51.659462+00:00
-- url     : https://prove2.me/submissions/8e527026-2e30-414e-bc5c-4da600febf05

import Mathlib
import Definitions.hex_d5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertibStatement
import Theorems.hex_f1.hex_c0.Thm_GlobalTheory_WhitBump_bumpInf_contDiffOn_invSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (f : Lie E n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ invSet E n → ContDiffOn ℝ ∞ (bumpInf f) (invSet E n) := by
  first | exact @GlobalTheory.WhitBump.bumpInf_contDiffOn_invSet | exact GlobalTheory.WhitBump.bumpInf_contDiffOn_invSet | (intros; apply GlobalTheory.WhitBump.bumpInf_contDiffOn_invSet <;> assumption)
end _root_.GlobalTheory.T
