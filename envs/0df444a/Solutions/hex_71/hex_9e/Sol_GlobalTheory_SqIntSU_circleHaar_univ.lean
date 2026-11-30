-- Prove2me | solution 1 for GlobalTheory.SqIntSU.circleHaar_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:27:19.48229+00:00
-- url     : https://prove2.me/submissions/484e2f61-a5a9-4acd-9e61-d036108b31e7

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
attribute [local instance] circleHaar_isHaar
namespace GlobalTheory.SqIntSU
theorem _root_.solution : circleHaar Set.univ = 1 := by
  have h := Measure.haarMeasure_self (G := Circle) (K₀ := ⊤)
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
end GlobalTheory.SqIntSU
