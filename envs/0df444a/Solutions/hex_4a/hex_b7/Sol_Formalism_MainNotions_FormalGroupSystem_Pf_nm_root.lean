-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nm_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:15.004365+00:00
-- url     : https://prove2.me/submissions/6a996312-fcec-4899-a006-a8b31a2ac569

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : nm_Hyp R p) {y : K} {k : ℕ} (hk : 0 < k) (hy : y ^ k ∈ R) : y ∈ R := by
  by_contra hyR
  have hy0 : y ≠ 0 := fun h0 => hyR (h0 ▸ R.zero_mem)
  have hinv : y⁻¹ ∈ R := (h.val y).resolve_left hyR
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : y ^ (m + 1) * y⁻¹ ^ m = y := by
    rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
  exact hyR (e ▸ R.mul_mem hy (R.pow_mem hinv _))
end Formalism.MainNotions.FormalGroupSystem.Pf
