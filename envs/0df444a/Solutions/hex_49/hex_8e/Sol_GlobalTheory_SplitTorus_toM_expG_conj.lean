-- Prove2me | solution 1 for GlobalTheory.SplitTorus.toM_expG_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:43:56.777856+00:00
-- url     : https://prove2.me/submissions/8b6dbdd4-d53d-4f6c-9ae6-74bd69817718

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_IwConst_IsCut_inG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.SplitTorus
theorem _root_.solution {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (d : Fin n → ℂ)
    (hX : inG ε (P * diagonal d * P⁻¹)) (t : ℝ) :
    toM (expG ε (P * diagonal d * P⁻¹) t) = P * diagonal (fun a => Complex.exp (t * d a)) * P⁻¹ := by
  rw [toM_expG ε _ t hX]
  rw [show (t : ℂ) • (P * diagonal d * P⁻¹) = P * diagonal ((t : ℂ) • d) * P⁻¹ by
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]]
  rw [Matrix.exp_conj _ _ hP, Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rfl
end GlobalTheory.SplitTorus
