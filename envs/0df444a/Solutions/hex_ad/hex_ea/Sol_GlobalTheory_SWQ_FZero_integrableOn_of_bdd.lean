-- Prove2me | solution 1 for GlobalTheory.SWQ.FZero.integrableOn_of_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:32.800034+00:00
-- url     : https://prove2.me/submissions/0e6e4ad7-7afe-4e39-92f4-18d3dfcf1ab9

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ.FZero
theorem _root_.solution {g : (Fin N → AF F) → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ u, ‖g u‖ ≤ C)
    (μ : Measure (Fin N → AF F)) (D : Set (Fin N → AF F)) (hD : μ D ≠ ∞) : IntegrableOn g D μ :=
  Measure.integrableOn_of_bounded hD hg.aestronglyMeasurable (M := C) (Filter.Eventually.of_forall hC)
end GlobalTheory.SWQ.FZero
