-- Prove2me | solution 1 for GlobalTheory.T.vandermonde_product_weight_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:11.510332+00:00
-- url     : https://prove2.me/submissions/869f60d8-bbb5-480e-a70d-4f878892e9d7

import Mathlib
import Definitions.hex_0b.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightMapAntisymmetricDeltaIdentity
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_8c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightMapAntisymmetricDeltaIdentityStatement
import Theorems.hex_c2.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_toWt_eq_C_mul_antisymDelta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (Q : MvPolynomial (Ψ × Fin N) ℝ) (v : ℝ), (∀ c : Ψ × Fin N → ℝ, eval c Q = v * ∏ τ : Ψ, ∏ i : Fin N, ∏ l ∈ Finset.Ioi i, ∑ m ∈ Finset.Ico i l, c (τ, m)) → toWt Q = C v * antisymDelta Ψ N ∧ 0 < eval (rhoWt Ψ N) (antisymDelta Ψ N) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.toWt_eq_C_mul_antisymDelta | exact GlobalTheory.CompanionTheory.Ar.PB.toWt_eq_C_mul_antisymDelta | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.toWt_eq_C_mul_antisymDelta <;> assumption)
end _root_.GlobalTheory.T
