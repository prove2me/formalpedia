-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.cdGauge_of_lamVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:57.81581+00:00
-- url     : https://prove2.me/submissions/d399dd93-b859-427f-9b87-0683884a37a3

import Definitions.hex_ef.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfA
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
import Definitions.hex_fd.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfT
import Definitions.hex_42.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfM
import Theorems.hex_d3.hex_f7.Thm_Formalism_MainNotions_S_Gauge_cdGauge_of_parts
import Theorems.hex_20.hex_76.Thm_Formalism_MainNotions_S_Gauge_l1BallDensity_signs
import Theorems.hex_91.hex_0d.Thm_Formalism_MainNotions_S_Gauge_l1BallMeasurable_signs
import Theorems.hex_a9.hex_50.Thm_Formalism_MainNotions_S_Gauge_setEq
import Theorems.hex_ce.hex_5c.Thm_Formalism_MainNotions_S_Gauge_upqIn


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hcd : Formalism.BasicNotions.cdScaleTie D)
    (hL : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), LamVol ε e)
    (n : ℕ) (ε : Fin n → Bool) : CdGauge D n ε :=
  cdGauge_of_parts D hcd (fun ε => l1BallDensity_signs ε) (fun ε => l1BallMeasurable_signs ε) hL (fun ε e => setEq ε e) (fun ε e => upqIn ε e) n ε
end Formalism.MainNotions.S.Gauge
