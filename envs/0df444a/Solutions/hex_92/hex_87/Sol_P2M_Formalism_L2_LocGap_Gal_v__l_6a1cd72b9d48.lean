-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_v__l_6a1cd72b9d48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:47.898026+00:00
-- url     : https://prove2.me/submissions/9597a021-8929-45e0-8110-10994fec2b18

import Mathlib
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Theorems.hex_b2.hex_8d.Thm_P2M_Formalism_L2_LocGap_Gal_v__eq_iff_33fbf04e283f
import Theorems.hex_69.hex_16.Thm_Formalism_L2_LocGap_Gal_norm_l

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
theorem _root_.solution : vΩ l ((l : ℕ) : Om l) = 1 := by
  have : vΩ l ((l : ℕ) : Om l) = ((1 : ℚ) : WithTop ℚ) := by
    rw [vΩ_eq_iff, norm_l]
    simp [Real.rpow_neg_one]
  rw [this]; rfl
end Formalism.L2.LocGap.Gal
