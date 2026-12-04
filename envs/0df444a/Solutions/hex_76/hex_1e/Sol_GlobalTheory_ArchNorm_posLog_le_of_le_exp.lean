-- Prove2me | solution 1 for GlobalTheory.ArchNorm.posLog_le_of_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:29:16.592914+00:00
-- url     : https://prove2.me/submissions/23bdd311-8add-46c0-8538-bd8824e9fd22

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_90.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanInfPosLogLe
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_18.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBoundStatement
import Definitions.hex_de.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedThetaStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_IsAnalyticGroupChart_log_exp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ArchNorm
namespace GlobalTheory.ArchNorm
theorem _root_.solution {y E : ℝ} (hy : 0 ≤ y) (hE : 0 ≤ E) (h : y ≤ Real.exp E) :
    Real.posLog y ≤ E := by
  refine (Real.posLog_le_posLog hy h).trans ?_
  rw [Real.posLog_apply, Real.log_exp]
  exact max_le hE le_rfl
end GlobalTheory.ArchNorm
