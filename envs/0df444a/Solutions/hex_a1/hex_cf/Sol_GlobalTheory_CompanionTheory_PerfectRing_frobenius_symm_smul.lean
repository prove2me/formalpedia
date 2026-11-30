-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectRing.frobenius_symm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:45.175994+00:00
-- url     : https://prove2.me/submissions/af800276-436b-4831-8f35-c1681c7a6434

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ec.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRingHomPowPrimePow
import Definitions.hex_0f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfFacts
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProduct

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectRing
namespace GlobalTheory.CompanionTheory.PerfectRing
theorem _root_.solution {p : ℕ} {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
    (FA : A ≃+* A) (hFA : ∀ x, FA x = x ^ p) (FC : C ≃+* C) (hFC : ∀ x, FC x = x ^ p)
    (a : A) (c : C) : FC.symm (a • c) = FA.symm a • FC.symm c := by
  apply FC.injective
  rw [RingEquiv.apply_symm_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
    RingEquiv.apply_symm_apply, hFC, ← map_pow (algebraMap A C), ← hFA (FA.symm a),
    RingEquiv.apply_symm_apply]
end GlobalTheory.CompanionTheory.PerfectRing
