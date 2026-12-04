-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.base_exists_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:29.037698+00:00
-- url     : https://prove2.me/submissions/5ee1b36b-c384-41d7-9f87-18686e007392

import Mathlib
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Theorems.hex_9f.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_period_pair_link
import Theorems.hex_2f.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_basePointExists
import Theorems.hex_e0.hex_1b.Thm_Formalism_L2_Ker_Base_nonempty_of
import Theorems.hex_70.hex_61.Thm_Formalism_L2_Ker_KapChoice_nonempty_of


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkBase :=
  fun D h1 h2 cc hcc δ hδ =>
    Base.nonempty_of cc δ (period_pair_link D cc hcc.1 δ hδ) (basePointExists D cc hcc δ hδ) h1 h2
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
