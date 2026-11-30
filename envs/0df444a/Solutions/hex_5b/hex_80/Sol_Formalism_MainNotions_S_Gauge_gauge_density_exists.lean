-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.gauge_density_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:56.804237+00:00
-- url     : https://prove2.me/submissions/cba58fe1-25ef-45e0-b0c7-ec234f54db19

import Definitions.hex_e0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensD
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
import Definitions.hex_93.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensJ
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensV
import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Theorems.hex_fc.hex_e7.Thm_Formalism_MainNotions_S_Gauge_ballFormOf
import Theorems.hex_1e.hex_ef.Thm_Formalism_MainNotions_S_Gauge_chartNhd
import Theorems.hex_a3.hex_0c.Thm_Formalism_MainNotions_S_Gauge_densOfBall
import Theorems.hex_9b.hex_e5.Thm_Formalism_MainNotions_S_Gauge_gaugeDens_of_parts
import Theorems.hex_c4.hex_03.Thm_Formalism_MainNotions_S_Gauge_jacInv
import Theorems.hex_fb.hex_92.Thm_Formalism_MainNotions_S_Gauge_locInvOf
import Theorems.hex_50.hex_c2.Thm_Formalism_MainNotions_S_Gauge_transC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool), GaugeDens ε := fun _ ε =>
  gaugeDens_of_parts ε (chartNhd ε) (transC ε) (jacInv ε) (locInvOf ε) (ballFormOf ε) (densOfBall ε)
end Formalism.MainNotions.S.Gauge
