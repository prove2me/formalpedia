-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_geometric_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:18.213365+00:00
-- url     : https://prove2.me/submissions/2a3f67dd-b841-462c-b33a-6362a4bedf39

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) {r j p : ℕ} (Lc : ModuliIntegralCharts.Loc D r j p) : Nonempty (LiftErrorLocal.GeoX Lc) := ⟨trivialGeoX Lc⟩
end Formalism.MainNotions.DIV.Inh
