-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:10:29.540218+00:00
-- url     : https://prove2.me/submissions/04283a2b-a2d1-451e-9e53-79824bdc648a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.PlOver
theorem _root_.solution (p : ℕ) (w : D.what₂.places.Pl) : 0 ≤ wt D p w := by
  unfold wt; positivity
end Formalism.BasicNotions.Examples₂.PlOver
