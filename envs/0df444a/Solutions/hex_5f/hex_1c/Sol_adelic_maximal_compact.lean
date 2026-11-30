-- Prove2me | solution 1 for adelic_maximal_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:38:40.446052+00:00
-- url     : https://prove2.me/submissions/d46ae81e-a85f-4c1d-a5ca-35ec1925a964

import Mathlib
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_01.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MaximalCompactConjugacy_Assembly
import Definitions.hex_3c.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeRealK
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_dc.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeMaxCpt
import Theorems.hex_a9.hex_26.Thm_PI_BridgeMaxCptWork_bridgeMaxCpt_of
import Theorems.hex_b6.hex_16.Thm_adelic_compact_finite_places
import Theorems.hex_d5.hex_c7.Thm_adelic_compact_real_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeK I :=
  PI.BridgeMaxCptWork.bridgeMaxCpt_of adelic_compact_real_places adelic_compact_finite_places
