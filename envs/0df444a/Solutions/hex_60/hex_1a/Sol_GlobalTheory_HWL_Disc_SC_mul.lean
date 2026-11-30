-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.SC.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:20:32.224475+00:00
-- url     : https://prove2.me/submissions/660b6ebd-22fb-4e5f-8b60-557df8fadd74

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
theorem _root_.solution {a b : K⟦X⟧} (ha : SC a) (hb : SC b) : SC (a * b) := by
  intro r hr0 hr1
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm (ha r hr0 hr1).norm (hb r hr0 hr1).norm).of_norm
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  rw [coeff_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun p hp => le_of_eq ?_
  rw [← mem_antidiagonal.1 hp, norm_mul, pow_add]; ring
end SC
end GlobalTheory.HWL.Disc
