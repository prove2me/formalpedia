-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_isoCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:52.261088+00:00
-- url     : https://prove2.me/submissions/10645084-0d48-48a2-8891-cb371d73e175

import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Theorems.hex_78.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dual_index
import Theorems.hex_0c.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (C₀ : ℝ) (hC : 1 ≤ C₀) (hI : IsoCount D C₀) : MsCount D C₀ :=
  msCount_of D C₀ hC hI (dual_index D)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
