-- Prove2me | solution 1 for GlobalTheory.ExtChar.unitScalar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:05.598141+00:00
-- url     : https://prove2.me/submissions/60c06724-5235-43ae-81db-1c860d73acbe

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S
open GlobalTheory.DSSU (SUJ)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtChar
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.ExtChar
theorem _root_.solution (z : Circle) : (unitScalar ε z)⁻¹ = unitScalar ε z⁻¹ := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← GlobalTheory.SqIntSU.unitScalar_mul, inv_mul_cancel, GlobalTheory.SqIntSU.unitScalar_one]
end GlobalTheory.ExtChar
