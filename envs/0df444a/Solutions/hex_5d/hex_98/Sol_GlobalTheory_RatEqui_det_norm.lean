-- Prove2me | solution 1 for GlobalTheory.RatEqui.det_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:12:55.992137+00:00
-- url     : https://prove2.me/submissions/49826f0b-d6d4-482f-a234-f8077322fe45

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuumStatement
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuumStatement
import Definitions.hex_45.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvaluesStatement
import Definitions.hex_1d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorVacuumExactConstantEvenRankStatement
import Definitions.hex_d4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmulStatement
import Definitions.hex_44.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackSecondGroupRationalPointEqDetSmulStatement
import Definitions.hex_9e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddEqOfEven
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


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
noncomputable section
open GlobalTheory GlobalTheory.RatEqui
namespace GlobalTheory.RatEqui
theorem _root_.solution {D : D7} {n : ℕ} {γ : Matrix (Fin n) (Fin n) D.host.E}
    (h : γ * (γ.map D.host.conj).transpose = 1) : γ.det * D.host.conj γ.det = 1 := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rw [← this]
  congr 1
  exact RingHom.map_det (D.host.conj : D.host.E →+* D.host.E) γ
end GlobalTheory.RatEqui
