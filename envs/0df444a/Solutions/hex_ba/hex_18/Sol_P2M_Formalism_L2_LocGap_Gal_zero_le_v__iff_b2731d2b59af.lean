-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_zero_le_v__iff_b2731d2b59af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:49.156172+00:00
-- url     : https://prove2.me/submissions/733fbf90-8838-4a07-afdc-38e79f3d3d2e

import Mathlib
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Theorems.hex_82.hex_dd.Thm_P2M_Formalism_L2_LocGap_Gal_le_v__iff_dc87ced9eeb7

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
theorem _root_.solution (x : Om l) : 0 ≤ vΩ l x ↔ ‖x‖ ≤ 1 := by
  have := le_vΩ_iff 0 x
  simpa using this
end Formalism.L2.LocGap.Gal
