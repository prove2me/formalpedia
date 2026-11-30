-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_le_v__iff_dc87ced9eeb7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:50.387104+00:00
-- url     : https://prove2.me/submissions/b8d914fd-3dcd-40bf-ad3d-f9b1759c7a01

import Mathlib
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Theorems.hex_ac.hex_56.Thm_P2M_Formalism_L2_LocGap_Gal_v__apply_c42f8599407d
import Theorems.hex_90.hex_03.Thm_P2M_Formalism_L2_LocGap_Gal_v__of_ne_bc9e3e7f88ce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (q : ℚ) (x : Om l) : (q : WithTop ℚ) ≤ vΩ l x ↔ ‖x‖ ≤ (l : ℝ) ^ (-(q : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    rw [vΩ_apply, vfun_zero, norm_zero]
    exact ⟨fun _ => (Real.rpow_pos_of_pos (by linarith [one_lt_l (l := l)]) _).le, fun _ => le_top⟩
  · rw [vΩ_of_ne hx, WithTop.coe_le_coe, norm_eq_rpow hx, Real.rpow_le_rpow_left_iff one_lt_l,
      neg_le_neg_iff]
    exact_mod_cast Iff.rfl
end Formalism.L2.LocGap.Gal
