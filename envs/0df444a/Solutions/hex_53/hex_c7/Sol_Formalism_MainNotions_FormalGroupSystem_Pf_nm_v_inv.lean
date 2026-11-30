-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:58.127873+00:00
-- url     : https://prove2.me/submissions/10c326f3-c49c-458d-82ad-9a36c5dbdfd2

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Theorems.hex_5b.hex_2b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_le_v
import Theorems.hex_42.hex_d4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_dich
import Theorems.hex_08.hex_45.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_mul_ge
import Theorems.hex_ee.hex_d1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_v_one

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
variable (R p)
variable {R p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : nm_Hyp R p) {x : K} (hx : x ≠ 0) : nm_v R p x⁻¹ = -nm_v R p x := by
  have hx' := inv_ne_zero hx
  have h1 : nm_v R p x + nm_v R p x⁻¹ ≤ 0 := by
    have := nm_v_mul_ge h hx hx'
    rwa [mul_inv_cancel₀ hx, nm_v_one h] at this
  have h2 : 0 ≤ nm_v R p x + nm_v R p x⁻¹ := by
    by_contra hneg
    have hlt : nm_v R p x < -nm_v R p x⁻¹ := by linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    rcases nm_dich h x q.num q.den with h3 | h3
    · have := nm_le_v h hx q.den_pos h3
      rw [← hq] at this
      linarith
    · have := nm_le_v h hx' q.den_pos h3
      have e : (((-q.num : ℤ)) : ℝ) / (q.den : ℝ) = -(q : ℝ) := by
        rw [hq]; push_cast; ring
      rw [e] at this
      linarith
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
