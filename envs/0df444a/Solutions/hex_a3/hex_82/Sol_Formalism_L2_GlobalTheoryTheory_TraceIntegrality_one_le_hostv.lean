-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.one_le_hostv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:22.211169+00:00
-- url     : https://prove2.me/submissions/79784ee2-5fde-4595-853a-bf7b06eaf658

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Theorems.hex_6b.hex_bd.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_two_le_rdE__e9706d9b4849
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
theorem _root_.solution (D : D7) : 1 ≤ D.host.v := by
  have := two_le_rdE' D
  show 1 ≤ D.host.rdE / 2
  linarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
