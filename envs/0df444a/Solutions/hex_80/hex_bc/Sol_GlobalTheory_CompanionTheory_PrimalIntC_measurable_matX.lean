-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.measurable_matX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:45.234267+00:00
-- url     : https://prove2.me/submissions/345a417b-b261-45d2-a415-2c5f0db2c6cf

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_19.hex_6f.Thm_GlobalTheory_CompanionTheory_PrimalIntC_continuous_mat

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
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution : Measurable matX := continuous_mat.measurable
end GlobalTheory.CompanionTheory.PrimalIntC
