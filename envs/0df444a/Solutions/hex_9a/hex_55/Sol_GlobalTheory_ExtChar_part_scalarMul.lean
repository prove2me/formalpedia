-- Prove2me | solution 1 for GlobalTheory.ExtChar.part_scalarMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:46.709044+00:00
-- url     : https://prove2.me/submissions/fccc68df-7c03-410f-ad74-f5a7c997e439

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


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
variable {n : ℕ} (ε : Fin n → Bool) [NeZero n]
namespace GlobalTheory.ExtChar
theorem _root_.solution (z : Circle) (g : SUJ ε) (i : ZMod n)
    (h : ∀ j, root ε (scalarMul ε (z, g)) j = z * ZMod.toCircle (i + j)) (j : ZMod n) :
    part ε (scalarMul ε (z, g)) j = cen ε (i + j) * g := by
  apply Subtype.ext
  show unitScalar ε (root ε (scalarMul ε (z, g)) j)⁻¹ * (unitScalar ε z * (g : UJ ε)) =
    unitScalar ε (ZMod.toCircle (i + j))⁻¹ * (g : UJ ε)
  have e : (z * ZMod.toCircle (i + j))⁻¹ * z = (ZMod.toCircle (i + j))⁻¹ := by
    rw [mul_inv, mul_comm z⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [h, ← mul_assoc, ← GlobalTheory.SqIntSU.unitScalar_mul, e]
end GlobalTheory.ExtChar
