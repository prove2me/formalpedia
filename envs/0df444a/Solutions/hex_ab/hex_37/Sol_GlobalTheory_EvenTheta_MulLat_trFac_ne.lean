-- Prove2me | solution 1 for GlobalTheory.EvenTheta.MulLat.trFac_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:54:03.303528+00:00
-- url     : https://prove2.me/submissions/9907bedd-6464-413a-b324-f94922ac7e2f

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaEqProdSigmaStarSquareQuotient
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyFibresEvenThetaSigmaStarSquareQuotient
import Definitions.hex_77.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEntireOfLocallyDvd
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarMulSqEqProdKernelQuotients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.MulLat
variable {Λ : AddSubgroup ℂ}
namespace GlobalTheory.EvenTheta.MulLat
theorem _root_.solution (z ω : ℂ) : GlobalTheory.EvenTheta.Fibres.trFac Λ z ω ≠ 0 := Complex.exp_ne_zero _
end GlobalTheory.EvenTheta.MulLat
