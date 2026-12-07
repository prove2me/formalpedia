-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.Meas.stronglyMeasurable_innQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:08.221913+00:00
-- url     : https://prove2.me/submissions/714f4f8b-2366-479f-a497-20be6d4af98c

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_29.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInv
import Theorems.hex_09.hex_ae.Thm_GlobalTheory_CompanionTheory_PerUC_Meas_continuous_innQ_integrand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.Meas
namespace GlobalTheory.CompanionTheory.PerUC.Meas
theorem _root_.solution (Ψ : Sw) :
    StronglyMeasurable fun p : M22 × ℂ × (Fin 2 → ℂ) => innQ Ψ 1 p.1 p.2.1 p.2.2 :=
  (continuous_innQ_integrand Ψ).stronglyMeasurable.integral_prod_right'
end GlobalTheory.CompanionTheory.PerUC.Meas
