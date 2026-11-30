-- Prove2me | solution 1 for PositivityTheory.RgBcC.avg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:38:08.114137+00:00
-- url     : https://prove2.me/submissions/69c1c6fe-b4d9-4b7d-aa8c-ed3b47e7600f

import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos
import Theorems.hex_62.hex_ce.Thm_PositivityTheory_RgBcC_CxeAvg_gram_comm
import Theorems.hex_43.hex_27.Thm_PositivityTheory_RgBcC_CxeAvg_gram_nonneg
import Theorems.hex_a0.hex_eb.Thm_PositivityTheory_RgBcC_CxeAvg_gram_strictPos
import Theorems.hex_69.hex_50.Thm_PositivityTheory_RgBcC_CxeAvg_gram_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.CxeAvg
namespace PositivityTheory.RgBcC
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) : Avg := by
  intro n lam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact IsStrictlyPositive.isUnit_cfcSqrt (gramQ lam) (gram_strictPos hF lam)
  · exact IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  · exact CFC.sqrt_mul_sqrt_self _ (gram_nonneg hF lam)
  · intro k; exact gram_inv hF lam k
  · intro U hU hc; exact gram_comm hF lam U hU hc
end PositivityTheory.RgBcC
