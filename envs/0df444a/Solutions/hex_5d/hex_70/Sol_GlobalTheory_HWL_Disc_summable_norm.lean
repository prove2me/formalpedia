-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.summable_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:44:05.293397+00:00
-- url     : https://prove2.me/submissions/9fb213a7-2053-4d5c-b3ae-452dcc5178f7

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Theorems.hex_0c.hex_79.Thm_GlobalTheory_HWL_Disc_exists_bound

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
variable [IsUltrametricDist K]
namespace GlobalTheory.HWL.Disc
theorem _root_.solution {y a : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (ha : SC a) (k : ℕ) :
    Summable fun m : ℕ => ‖coeff m a * coeff k (y ^ m)‖ := by
  obtain ⟨r, C, h0, h1, h⟩ := exists_bound hy k
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun m => ?_) ((ha r h0 h1).mul_right C)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h m) (norm_nonneg _)
end GlobalTheory.HWL.Disc
