-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.colTieW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:16:59.891485+00:00
-- url     : https://prove2.me/submissions/846eef20-d39a-42b8-b62c-40c6e7430a72

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_4a.hex_e2.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkGLOBAL7Tied4
import Definitions.hex_93.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValS
import Theorems.hex_10.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colTie_of_colTieW
import Theorems.hex_da.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colTieW_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Formalism.MainNotions.GlobalTheoryTheory.Inhab
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {D : D7} {u : D.what₂.Word} (B : ColBase D u) : ColTieW B ↔ ColTie B :=
  ⟨colTie_of_colTieW B, colTieW_of B⟩
end Formalism.L2.GlobalTheoryTheory.ColValS
