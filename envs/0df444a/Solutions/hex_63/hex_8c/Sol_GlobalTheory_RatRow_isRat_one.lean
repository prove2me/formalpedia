-- Prove2me | solution 1 for GlobalTheory.RatRow.isRat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:17:35.004056+00:00
-- url     : https://prove2.me/submissions/4e1deb13-4265-4d8f-8cb2-21da3f6615da

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_be.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDvdMulInvolutionAddOne
import Definitions.hex_3c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddingsStatement
import Definitions.hex_8b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLatticesStatement
import Definitions.hex_ce.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryThetaConstantEqInverseDeterminantPhaseStatement
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.RatRow
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.RatRow
theorem _root_.solution (D : D7) (N : ℕ) : IsRat D ((1 : GA D N) : GL (Fin N) (AE D)) 1 := by
  unfold IsRat
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rfl
end GlobalTheory.RatRow
