-- Prove2me | solution 1 for GlobalTheory.DSUFromSU.torusPt_eq_scalarMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:50.974946+00:00
-- url     : https://prove2.me/submissions/df2782d1-0a13-4526-8397-012f411b7125

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_DSSU_exists_isHaarMeasure_SUJ
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.SUChar GlobalTheory.Published
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset IsParS IsParU IsHCS IsHCU Ext exists_isHaarMeasure_SUJ)
open GlobalTheory.DSId (IsHCDS)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
open GlobalTheory GlobalTheory.DSUFromSU
variable {n : ℕ}
namespace GlobalTheory.DSUFromSU
theorem _root_.solution (ε : Fin n → Bool) (θ : Fin n → ℝ) (φ : ℝ) (h : ∑ a, (θ a - φ) = 0) :
    torusPt ε θ = scalarMul ε (Circle.exp φ, suTorusPt ε (fun a => θ a - φ) h) := by
  apply Subtype.ext
  apply Units.ext
  show diagonal (fun a => Complex.exp (θ a * Complex.I)) =
    (Circle.exp φ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun a => Complex.exp (((θ a - φ : ℝ) : ℂ) * Complex.I))
  rw [Matrix.smul_mul, Matrix.one_mul, ← diagonal_smul]
  congr 1
  funext a
  rw [Pi.smul_apply, smul_eq_mul, Circle.coe_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring
end GlobalTheory.DSUFromSU
