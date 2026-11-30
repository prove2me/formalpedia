-- Prove2me | solution 1 for PI.NRL.hT_osmul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:20:57.238538+00:00
-- url     : https://prove2.me/submissions/784951a2-32cc-4a11-b0ff-feaa00fcf985

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
import Definitions.hex_d0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_HTOsmulRight
import Theorems.hex_fe.hex_d9.Thm_PI_NRL_smul_coe
import Theorems.hex_3f.hex_d0.Thm_Reformulated_AutPerF_CK_smul_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.NRL
theorem _root_.solution (a : 𝓞 E) (y w : S.V) : S.hT (a • y) w = star (a : E) * S.hT y w := by
  rw [← smul_coe, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply]
end PI.NRL
