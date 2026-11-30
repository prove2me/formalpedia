-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LaurSplit.coeff_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:25.369526+00:00
-- url     : https://prove2.me/submissions/49f800e7-7083-4656-b67a-556f318f2518

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_54.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqCOfToLaurentEqInvert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LaurSplit
variable {K : Type} [CommRing K]
namespace GlobalTheory.CompanionTheory.LaurSplit
theorem _root_.solution (p : Polynomial K) (k : ℕ) :
    (Polynomial.toLaurent p).coeff (k : ℤ) = p.coeff k := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ k
end GlobalTheory.CompanionTheory.LaurSplit
