-- Prove2me | solution 1 for GlobalTheory.ExtCharCont.isRegSS_unitScalar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:29.352326+00:00
-- url     : https://prove2.me/submissions/a35ea450-368b-4b07-a0d8-b6d9b9649141

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
import Theorems.hex_de.hex_3b.Thm_GlobalTheory_ExtCharCont_isRegSS_smul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharCont
open GlobalTheory.ExtChar Polynomial
variable {n : ℕ} (ε : Fin n → Bool)
variable [NeZero n]
namespace GlobalTheory.ExtCharCont
theorem _root_.solution (z : Circle) (y : UJ ε) (h : IsRegSS (ujMat ε y)) :
    IsRegSS (ujMat ε (unitScalar ε z * y)) := by
  have e : ujMat ε (unitScalar ε z * y) = (z : ℂ) • ujMat ε y := by
    show (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) * ujMat ε y = _
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [e]
  exact isRegSS_smul _ (Circle.coe_ne_zero z) h
end GlobalTheory.ExtCharCont
