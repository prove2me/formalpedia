-- Prove2me | solution 1 for Formalism.MainNotions.J.orbits_and_orders_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:59:06.702269+00:00
-- url     : https://prove2.me/submissions/4eeeb7d4-06b1-4f3f-b796-596782687bb1

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Theorems.hex_84.hex_60.Thm_Formalism_FrobeniusOrbits_hostOrbits
import Theorems.hex_4f.hex_f6.Thm_Formalism_FrobeniusOrbits_hostOrbitsFin
import Theorems.hex_29.hex_c7.Thm_Formalism_FrobeniusOrbits_hostOrbitsPlaces
import Theorems.hex_42.hex_db.Thm_Formalism_FrobeniusOrbits_hostOrders
import Theorems.hex_ea.hex_b7.Thm_Formalism_HC_Frame_hostOrbits
import Theorems.hex_62.hex_20.Thm_Formalism_HC_Frame_hostOrbitsPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.J
theorem _root_.solution : LocalQuadraticParts.HostOrbitConditions := by
  exact ⟨Formalism.FrobeniusOrbits.hostOrbits, Formalism.FrobeniusOrbits.hostOrbitsPlaces, Formalism.FrobeniusOrbits.hostOrbitsFin.2.2.1, Formalism.FrobeniusOrbits.hostOrders⟩
end Formalism.MainNotions.J
