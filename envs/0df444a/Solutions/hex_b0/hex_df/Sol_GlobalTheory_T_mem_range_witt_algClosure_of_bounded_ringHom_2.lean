-- Prove2me | solution 2 for GlobalTheory.T.mem_range_witt_algClosure_of_bounded_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:30.095828+00:00
-- url     : https://prove2.me/submissions/f8d2a2ee-c7b4-4f8b-84d3-134bbb73cc55

import Mathlib
import Definitions.hex_f4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHom
import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_2c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHomStatement
import Theorems.hex_40.hex_c0.Thm_GlobalTheory_mem_range_wToC_of_pow_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (W : Type) [CommRing W], 0 < n → (∀ x : W, (p : W) ∣ x ^ (p ^ n) - x) → IsAdicComplete (Ideal.span {(p : W)}) W → ∀ φ : W →+* ℂ_[p], (∀ x, ‖φ x‖ ≤ 1) → ∀ x, φ x ∈ Set.range (Formalism.L2.G.Pend.wToC p) := by
  first | exact @GlobalTheory.mem_range_wToC_of_pow_congr | exact GlobalTheory.mem_range_wToC_of_pow_congr | (intros; apply GlobalTheory.mem_range_wToC_of_pow_congr <;> assumption)
end _root_.GlobalTheory.T
