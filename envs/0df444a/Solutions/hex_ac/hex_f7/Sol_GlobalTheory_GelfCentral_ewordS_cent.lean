-- Prove2me | solution 1 for GlobalTheory.GelfCentral.ewordS_cent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:05:01.863973+00:00
-- url     : https://prove2.me/submissions/fbdaf57c-2bee-4e49-9951-33c716fe0899

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecialStatement
import Definitions.hex_a7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroupStatement
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegreeStatement
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansionStatement
import Definitions.hex_1c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GelfCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.GelfCentral
theorem _root_.solution {ε : Fin n → Bool} {m : ℤ} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : Cent ε m G)
    (w : List (Fin n × Fin n)) : Cent ε m (EwordS ε w G) := by
  induction w with
  | nil => exact h
  | cons p w ih => exact ec_cent ih _
end GlobalTheory.GelfCentral
