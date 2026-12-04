-- Prove2me | solution 1 for GlobalTheory.ExtChar.root_scalarMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:57:46.056952+00:00
-- url     : https://prove2.me/submissions/187c4ca8-2afd-4dac-a8d6-e1fe8f44d7c4

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Theorems.hex_7c.hex_b9.Thm_GlobalTheory_ExtChar_exists_toCircle_eq
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_SqIntSU_scalarMul_apply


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
theorem _root_.solution (z : Circle) (g : SUJ ε) :
    ∃ i : ZMod n, ∀ j, root ε (scalarMul ε (z, g)) j = z * ZMod.toCircle (i + j) := by
  have hdet : (umat (scalarMul ε (z, g))).det = (z : ℂ) ^ n := by
    rw [GlobalTheory.SqIntSU.scalarMul_apply, det_unitScalar_mul]
    have : (umat (g : UJ ε)).det = 1 := g.2
    rw [this, mul_one]
  have hd : detRoot ε (scalarMul ε (z, g)) ^ n = z ^ n :=
    Circle.ext (by rw [Circle.coe_pow, Circle.coe_pow, detRoot_pow ε (NeZero.ne n), hdet])
  have hw : (detRoot ε (scalarMul ε (z, g)) * z⁻¹) ^ n = 1 := by
    rw [mul_pow, hd, inv_pow, mul_inv_cancel]
  obtain ⟨i, hi⟩ := exists_toCircle_eq (n := n) _ hw
  refine ⟨i, fun j => ?_⟩
  rw [root, AddChar.map_add_eq_mul, hi, mul_comm (detRoot ε _) z⁻¹, mul_assoc, mul_inv_cancel_left]
end GlobalTheory.ExtChar
