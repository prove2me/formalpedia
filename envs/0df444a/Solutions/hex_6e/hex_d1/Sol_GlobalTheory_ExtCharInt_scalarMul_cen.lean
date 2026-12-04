-- Prove2me | solution 1 for GlobalTheory.ExtCharInt.scalarMul_cen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:13.601919+00:00
-- url     : https://prove2.me/submissions/895d7e3f-0c86-4d53-b2a3-25bb75611323

import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyIntegrableSnd
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_SqIntSU_scalarMul_apply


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
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharInt
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special GlobalTheory.DSSU.borelSpace_SUJ
namespace GlobalTheory.ExtCharInt
theorem _root_.solution {n : ℕ} [NeZero n] (ε : Fin n → Bool) (j : ZMod n) (z : Circle) (g : SUJ ε) :
    scalarMul ε (z * ZMod.toCircle j, GlobalTheory.ExtChar.cen ε j * g) = scalarMul ε (z, g) := by
  rw [GlobalTheory.SqIntSU.scalarMul_apply, GlobalTheory.SqIntSU.scalarMul_apply]
  show GlobalTheory.SqIntSU.unitScalar ε (z * ZMod.toCircle j) *
      (GlobalTheory.SqIntSU.unitScalar ε (ZMod.toCircle j)⁻¹ * (g : UJ ε)) = _
  rw [← mul_assoc, ← GlobalTheory.SqIntSU.unitScalar_mul, mul_inv_cancel_right]
end GlobalTheory.ExtCharInt
