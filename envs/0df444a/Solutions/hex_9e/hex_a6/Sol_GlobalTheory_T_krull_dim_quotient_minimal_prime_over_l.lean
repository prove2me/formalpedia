-- Prove2me | solution 1 for GlobalTheory.T.krull_dim_quotient_minimal_prime_over_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:06.166832+00:00
-- url     : https://prove2.me/submissions/05459bc7-b662-415f-8caa-fd5e578631cd

import Mathlib
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimQuotientMinimalPrimeOverL
import Mathlib
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_ca.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimQuotientMinimalPrimeOverLStatement
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_ringKrullDim_quotient_eq_trdeg_of_mem_minimalPrimes_natPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A] (l : ℕ) [Fact l.Prime] (q : Ideal A) [q.IsPrime], q ∈ (Ideal.span {(l : A)}).minimalPrimes → ∀ d : ℕ, Algebra.trdeg ℤ A = d → ringKrullDim (A ⧸ q) = d := by
  first | exact @GlobalTheory.ringKrullDim_quotient_eq_trdeg_of_mem_minimalPrimes_natPrime | exact GlobalTheory.ringKrullDim_quotient_eq_trdeg_of_mem_minimalPrimes_natPrime | (intros; apply GlobalTheory.ringKrullDim_quotient_eq_trdeg_of_mem_minimalPrimes_natPrime <;> assumption)
end _root_.GlobalTheory.T
