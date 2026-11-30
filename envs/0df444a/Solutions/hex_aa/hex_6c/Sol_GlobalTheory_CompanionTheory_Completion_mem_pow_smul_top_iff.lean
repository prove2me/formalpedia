-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Completion.mem_pow_smul_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:00:56.310463+00:00
-- url     : https://prove2.me/submissions/2c65b8c4-420c-4ce5-95b9-6524fed3fddd

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinementStatement
import Definitions.hex_b9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPowSmulTopIff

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Completion
namespace GlobalTheory.CompanionTheory.Completion
theorem _root_.solution {T : Type} [CommRing T] (t y : T) (n : ℕ) :
    y ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule T T) ↔ y ∈ Ideal.span {t ^ n} := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
end GlobalTheory.CompanionTheory.Completion
