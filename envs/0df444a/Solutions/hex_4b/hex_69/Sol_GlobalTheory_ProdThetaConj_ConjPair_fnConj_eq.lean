-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.ConjPair.fnConj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:20:45.144652+00:00
-- url     : https://prove2.me/submissions/d1dddcbc-7a6d-4d20-aad7-94ae75ddddbb

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Theorems.hex_48.hex_fd.Thm_GlobalTheory_ProdThetaConj_tsum_taylor_mono
import Theorems.hex_32.hex_ef.Thm_GlobalTheory_ProdThetaConj_ConjPair_taylor_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ProdThetaConj
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
variable {D : D7} {N N' : ℕ} {s : ℂ →+* ℂ}
namespace GlobalTheory.ProdThetaConj
namespace ConjPair
theorem _root_.solution {F F' : VC D N N' → ℂ} (h : ConjPair D s F F')
    {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
    (hs : ∀ α, cj M ρ (Formalism.MainNotions.TaylorLogMetric.taylor D F α) = s (Formalism.MainNotions.TaylorLogMetric.taylor D F α)) :
    fnConj D M ρ F = F' := by
  funext z
  rw [← tsum_taylor_mono D h.2.1 z, fnConj]
  refine tsum_congr fun α => ?_
  rw [← h.taylor_eq, ← hs, cj]
end ConjPair
end GlobalTheory.ProdThetaConj
