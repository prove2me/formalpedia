-- Prove2me | solution 1 for PI.OrbAddUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:22.606334+00:00
-- url     : https://prove2.me/submissions/4fa96dd5-6a41-440f-8514-333186a8198a

import Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
import Definitions.hex_20.hex_a3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddUp
import Theorems.hex_01.hex_f7.Thm_PI_OrbJet_AU_orbAddUp_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PI
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitsAddLowerBound E :=
  PI.OrbJet.AU.orbAddUp_main
end PI
