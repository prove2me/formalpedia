-- Prove2me | solution 2 for GlobalTheory.SqIntSU.scalarMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:55.497568+00:00
-- url     : https://prove2.me/submissions/9df2756b-1dc9-4bdb-ba8e-9c3cdbc1bda0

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
attribute [local instance] locallyCompact_special
attribute [local instance] secondCountable_special
attribute [local instance] sigmaCompact_special
theorem solution (z : Circle) (g : SUJ ε) : scalarMul ε (z, g) = unitScalar ε z * (g : UJ ε) := by 
  rfl
