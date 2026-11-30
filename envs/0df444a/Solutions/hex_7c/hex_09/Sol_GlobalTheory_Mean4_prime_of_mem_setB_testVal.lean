-- Prove2me | solution 1 for GlobalTheory.Mean4.prime_of_mem_setB_testVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:41:03.021477+00:00
-- url     : https://prove2.me/submissions/ada7a793-f11f-461f-9c52-15d3a8123a03

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_fd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqEmptyAddSumOfPrimeIncrements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution {D : D7} (Y : ShimX D.what₂.Tau) (B : ℝ) : ∀ p ∈ setB Y B, p.Prime := by
  intro p hp
  unfold setB at hp
  rcases Finset.mem_union.1 hp with h | h
  · exact (Finset.mem_filter.1 h).2
  · rcases Finset.mem_union.1 h with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Y.lev_prime p h
end GlobalTheory.Mean4
