-- Prove2me | solution 1 for Formalism.CohomologicalDescent.SL2BinomialLattices.witness_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:06.02906+00:00
-- url     : https://prove2.me/submissions/6abbb8ee-83ae-4b80-b9f2-2a7009fa29b9

import Definitions.hex_bf.hex_a4.Def_Formalism_PieriBlockIdeals_ExponentBoundCounterexample
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_b5.hex_8f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CountLeftInvSeqAlternatingWordEven
import Definitions.hex_ed.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_MaxValEqZeroOfLt
import Definitions.hex_a6.hex_ee.Def_Formalism_RankGapBounds_RankGapProofs_FormsTensorLocalization
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Theorems.hex_1e.hex_65.Thm_Formalism_CohomologicalDescent_SL2BinomialLattices_maxVal_thirteen_eq_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial CategoryTheory TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.SL2BinomialLattices
open Formalism.GradedWeylDivisibility Formalism.RankGapBounds.JumpSetsAlt Formalism.CohomologicalDescent.LA
universe u v u' v'
namespace Formalism.CohomologicalDescent.SL2BinomialLattices
theorem _root_.solution : ExponentBoundCounterexample := by
  constructor
  · unfold eExp
    have h : ∀ p ∈ posPairs 24, Formalism.RankGapBounds.JumpSetsAlt.maxVal 13
        (((46 : ℤ) - 2 * (p.1.val : ℤ)) - ((46 : ℤ) - 2 * (p.2.val : ℤ)) - 1).toNat = _ :=
      fun p _ => maxVal_thirteen_eq_sup _ (by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        omega)
    rw [Finset.sum_congr rfl h]
    decide +kernel
  · norm_num
end Formalism.CohomologicalDescent.SL2BinomialLattices
