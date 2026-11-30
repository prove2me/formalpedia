-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotUnfold.tsum_equiv_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:28:27.634399+00:00
-- url     : https://prove2.me/submissions/ed1c5bce-efd5-475d-9927-c27e1f14d570

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
namespace GlobalTheory.CompanionTheory.QuotUnfold
theorem _root_.solution {K Q S : Type*} (e : Q × S ≃ K) (a : K → ℂ) (hs : Summable a) :
    ∑' k, a k = ∑' q, ∑' s, a (e (q, s)) := by
  rw [← e.tsum_eq a]
  exact (e.summable_iff.2 hs).tsum_prod
end GlobalTheory.CompanionTheory.QuotUnfold
