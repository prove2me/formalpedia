-- Prove2me | solution 1 for GlobalTheory.T.exists_real_span_eq_conjFixedPrime_mul_relNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:15:01.765724+00:00
-- url     : https://prove2.me/submissions/fa8740df-db75-4f50-bc7d-63a3762d0968

import Mathlib
import Definitions.hex_b0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNorm
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_db.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNormStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ed.hex_64.Thm_GlobalTheory_FixedPrimeNorm_exists_span_eq_prime_mul_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (P : Ideal (𝓞 D.host.E)), P.IsPrime → P ≠ ⊥ → D.host.conj • P = P → ∃ (t : 𝓞 D.host.E) (B : Ideal (𝓞 D.host.E)), t ≠ 0 ∧ D.host.conj (t : D.host.E) = t ∧ Ideal.span {t} = P * B * (D.host.conj • B) := by
  first | exact @GlobalTheory.FixedPrimeNorm.exists_span_eq_prime_mul_norm | exact GlobalTheory.FixedPrimeNorm.exists_span_eq_prime_mul_norm | (intros; apply GlobalTheory.FixedPrimeNorm.exists_span_eq_prime_mul_norm <;> assumption)
end _root_.GlobalTheory.T
