-- Prove2me | solution 1 for GlobalTheory.T.measurable_whittaker_inner_quotient_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:47:05.713924+00:00
-- url     : https://prove2.me/submissions/90aaafba-1bf6-4657-93c2-c959ff176e85

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInv
import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_2f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInvStatement
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_CompanionTheory_PerUC_Meas_measurable_whittakerGL2_inner_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : ℕ) (Ψ : Ad3.K.LC.Sw), Measurable (fun p : ℂˣ × Ad3.K.LC.M22 => Ad3.K.LC.C.W2 k (Ad3.K.LC.C.innQ Ψ 1 p.2 (p.1 : ℂ)⁻¹) (Matrix.of p.2)⁻¹) := by
  first | exact @GlobalTheory.CompanionTheory.PerUC.Meas.measurable_whittakerGL2_inner_quotient | exact GlobalTheory.CompanionTheory.PerUC.Meas.measurable_whittakerGL2_inner_quotient | (intros; apply GlobalTheory.CompanionTheory.PerUC.Meas.measurable_whittakerGL2_inner_quotient <;> assumption)
end _root_.GlobalTheory.T
