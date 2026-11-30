-- Prove2me | solution 1 for PI.OrbAddOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:50.83924+00:00
-- url     : https://prove2.me/submissions/54732bbc-70ad-4bb8-8112-50570e000917

import Definitions.hex_d0.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_OrbitsAddAtConjugate
import Definitions.hex_b4.hex_f3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddOne
import Theorems.hex_9e.hex_27.Thm_PI_OrbJet_AO_orbitsAddAtConjugate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PI
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (E : PI.OrbJet.Ent D), PI.OrbJet.OrbitsAddAtConjugate E :=
  PI.OrbJet.AO.orbitsAddAtConjugate
end PI
