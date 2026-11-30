-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.SC.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:39:22.728393+00:00
-- url     : https://prove2.me/submissions/e109c9b3-3d77-4eb7-837e-adf6fb9adc02

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
namespace GlobalTheory.HWL.Disc
namespace SC
theorem _root_.solution {a b : K⟦X⟧} (ha : SC a) (hb : SC b) : SC (a + b) := by
  intro r hr0 hr1
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((ha r hr0 hr1).add (hb r hr0 hr1))
  rw [← add_mul, map_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
end SC
end GlobalTheory.HWL.Disc
