-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfGenRec_of_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:25.15427+00:00
-- url     : https://prove2.me/submissions/c92d1c01-9fd5-4e47-9fd0-b8c01a30e237

import Mathlib
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Theorems.hex_c6.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_Hf_embV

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
theorem _root_.solution (h : HfArithRec) : HfGenRec := by
  intro D cc hcc δ hδ h0 N N' L L' hA c hc c' hc' A hA' B hB'
  rw [FL.Hf_embV D (tor0 D cc δ) (fun _ _ => rfl) A B]
  exact h D cc hcc δ hδ h0 N N' L L' hA c hc c' hc' A hA' B hB'
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
