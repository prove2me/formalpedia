-- Prove2me | solution 1 for GlobalTheory.ThetaConj.taylorCoeff_evenTheta_cmCurve_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:20.648238+00:00
-- url     : https://prove2.me/submissions/5f2c938e-d37f-47c4-a5c9-1c53d3864fe6

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Theorems.hex_e8.hex_93.Thm_GlobalTheory_ThetaConj_taylorCoeff_evenTheta_eq_normalised_translate
import Theorems.hex_38.hex_78.Thm_GlobalTheory_ThetaConj_coef_translate_mem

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
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (h : Crv D cc δ) {t : ℂ}
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t) (n : ℕ) : coef1 (GL3Theta.th0 (lamOf D cc δ) t) n ∈ TaylorLogMetric.Qbar := by
  have hx : InRationalLattice (lamOf D cc δ) t := ⟨2, by norm_num, by exact_mod_cast ht.1⟩
  rw [taylorCoeff_evenTheta_eq_normalised_translate]
  exact div_mem (coef_translate_mem h hx n) (coef_translate_mem h hx 0)
end GlobalTheory.ThetaConj
