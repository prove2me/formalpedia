-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.coeff_aeval_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:18:50.79274+00:00
-- url     : https://prove2.me/submissions/1304f888-e624-4315-95c6-2c6d5aa5dfdb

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
theorem _root_.solution (y a : K⟦X⟧) (k m : ℕ) :
    coeff k (Polynomial.aeval y (trunc m a)) = ∑ i ∈ range m, coeff i a * coeff k (y ^ i) := by
  rw [Polynomial.aeval_def, eval₂_trunc_eq_sum_range, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
end GlobalTheory.HWL.Disc
