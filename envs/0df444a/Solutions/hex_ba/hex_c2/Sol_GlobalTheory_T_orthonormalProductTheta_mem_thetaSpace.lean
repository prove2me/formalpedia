-- Prove2me | solution 1 for GlobalTheory.T.orthonormalProductTheta_mem_thetaSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:02:56.407773+00:00
-- url     : https://prove2.me/submissions/7b7105f6-12b0-42a0-9df6-01651d8234f2

import Mathlib
import Definitions.hex_ad.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalProductThetaMemThetaSpace
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_69.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalProductThetaMemThetaSpaceStatement
import Theorems.hex_70.hex_10.Thm_GlobalTheory_OrthoProdTheta_pullB_mem_ThSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Tor D) (N N' r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), (∀ i j, coordB D T b i (embV D T (b j)) = if i = j then 1 else 0) → ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ ω ∈ T.abelian₂, ∃ m : ℤ, q1 D T.abelian₂ ω = (m : ℝ) ∧ ∀ z, (-1 : ℂ) ^ m * U1 T.abelian₂ ω g z = g z) → pullB D T b g ∈ ThSp D T (LaB D T b) := by
  first | exact @GlobalTheory.OrthoProdTheta.pullB_mem_ThSp | exact GlobalTheory.OrthoProdTheta.pullB_mem_ThSp | (intros; apply GlobalTheory.OrthoProdTheta.pullB_mem_ThSp <;> assumption)
end _root_.GlobalTheory.T
