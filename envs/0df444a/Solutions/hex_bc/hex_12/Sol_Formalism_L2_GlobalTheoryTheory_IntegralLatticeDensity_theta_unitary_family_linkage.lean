-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_unitary_family_linkage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:18:54.912748+00:00
-- url     : https://prove2.me/submissions/3f82da18-a6a9-4258-bf92-eba49272ca68

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_25.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThUFam_of_ThU
import Theorems.hex_d7.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_unitary_linkage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkThUFam := by
  exact LinkThUFam_of_ThU theta_unitary_linkage
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
