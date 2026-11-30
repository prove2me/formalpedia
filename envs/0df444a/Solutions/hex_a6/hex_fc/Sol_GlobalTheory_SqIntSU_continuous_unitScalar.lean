-- Prove2me | solution 1 for GlobalTheory.SqIntSU.continuous_unitScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:20.541427+00:00
-- url     : https://prove2.me/submissions/41fa89dc-1c8f-4d6e-945d-0442f8bf3ea7

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
variable {n : ℕ}
attribute [local instance] circleBorelMS
attribute [local instance] circleBorelSpace
variable (ε : Fin n → Bool)
namespace GlobalTheory.SqIntSU
theorem _root_.solution : Continuous (unitScalar ε) := by
  apply Continuous.subtype_mk
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun z : Circle => (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    fun_prop
  · show Continuous fun z : Circle => star (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    fun_prop
end GlobalTheory.SqIntSU
