-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecFubini.psiC_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:51.489535+00:00
-- url     : https://prove2.me/submissions/d7f9712a-8fd0-4136-b3e6-406aac8a5628

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.SecFubini
theorem _root_.solution (x : ℂ) : ‖psiC x‖ = 1 := by
  unfold psiC
  have h : (-2 * (Real.pi : ℂ) * Complex.I * (2 * (x.re : ℂ))) =
      ((-2 * Real.pi * (2 * x.re) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.SecFubini
