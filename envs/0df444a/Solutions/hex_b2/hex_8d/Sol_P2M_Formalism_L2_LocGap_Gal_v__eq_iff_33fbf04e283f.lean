-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_v__eq_iff_33fbf04e283f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:52.966084+00:00
-- url     : https://prove2.me/submissions/54a00687-a18a-42ef-9015-15c2f7100562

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
theorem _root_.solution (q : ℚ) (x : Om l) : vΩ l x = (q : WithTop ℚ) ↔ ‖x‖ = (l : ℝ) ^ (-(q : ℝ)) := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [vΩ_apply, vfun_zero] at h
      exact WithTop.top_ne_coe h
    rw [vΩ_of_ne hx, WithTop.coe_inj] at h
    rw [norm_eq_rpow hx, h]
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      exact (Real.rpow_pos_of_pos (by linarith [one_lt_l (l := l)]) _).ne h
    rw [vΩ_of_ne hx, vq_eq_of_norm h]
end Formalism.L2.LocGap.Gal
