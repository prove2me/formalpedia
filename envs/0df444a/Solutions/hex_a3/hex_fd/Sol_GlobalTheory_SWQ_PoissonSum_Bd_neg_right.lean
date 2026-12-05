-- Prove2me | solution 1 for GlobalTheory.SWQ.PoissonSum.Bd_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:40:53.718853+00:00
-- url     : https://prove2.me/submissions/bfa0ca6a-b18d-465b-b786-a75c994b27df

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_08.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RapidDecayAdelicIntegrablePeriodisationContinuouStatement
import Definitions.hex_d7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicFourierSeriesOfSummableCoefficientsStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PoissonSummationAdelicTuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.PoissonSum
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem solution (a : Fin N → F) (u w : Fin N → AF F) :
    Bd (AF F) a u (-w) = -Bd (AF F) a u w := by
  simp only [Bd, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp only [Pi.neg_apply]; ring
