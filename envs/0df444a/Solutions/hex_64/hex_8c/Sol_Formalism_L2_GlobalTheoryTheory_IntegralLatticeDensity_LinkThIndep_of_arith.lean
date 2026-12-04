-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThIndep_of_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:20:38.153281+00:00
-- url     : https://prove2.me/submissions/d633cd8e-7dc7-42f1-aae6-787e3927672f

import Mathlib
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Theorems.hex_9d.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_HfGenRec_of_arith
import Theorems.hex_c9.hex_3e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_LinkThIndep_of_gen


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (hA : HfArithRec) (hB : SelfDualRec) : LinkThIndep :=
  LinkThIndep_of_gen (HfGenRec_of_arith hA) hB
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
