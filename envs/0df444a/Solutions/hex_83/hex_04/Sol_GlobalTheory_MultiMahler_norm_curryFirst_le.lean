-- Prove2me | solution 1 for GlobalTheory.MultiMahler.norm_curryFirst_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:33.120034+00:00
-- url     : https://prove2.me/submissions/bb0dbe07-b805-4408-9d1e-6a6fcd8ffc1f

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped BigOperators Topology
open GlobalTheory GlobalTheory.MultiMahler
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MultiMahler
theorem _root_.solution {g : ℕ} (F : C(Fin (g + 1) → ℤ_[q], ℂ_[q])) :
    ‖curryFirst F‖ ≤ ‖F‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro a
  exact F.norm_coe_le_norm _
end GlobalTheory.MultiMahler
