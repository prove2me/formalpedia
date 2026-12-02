-- Prove2me | solution 1 for GlobalTheory.NormSum.RepInv.isRat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:11.14878+00:00
-- url     : https://prove2.me/submissions/24a8103e-b974-4110-bc2b-2577058a9ff4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_02.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinearStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
import Definitions.hex_38.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariantStatement
import Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembershipStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta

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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepInv
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
namespace GlobalTheory.NormSum.RepInv
theorem _root_.solution (D : D7) (N : ℕ) : IsRat D ((1 : GA D N) : GL (Fin N) (AE D)) 1 := by
  unfold IsRat
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rfl
end GlobalTheory.NormSum.RepInv
