-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.continuous_psiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:36.144227+00:00
-- url     : https://prove2.me/submissions/f8875a20-61bc-4064-a0cb-4e6fc68b4083

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex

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
theorem _root_.solution : Continuous psiC := by
  unfold psiC
  have : Continuous fun x : ℂ => ((x.re : ℝ) : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_re
  fun_prop
end GlobalTheory.CompanionTheory.PrimalIntC
