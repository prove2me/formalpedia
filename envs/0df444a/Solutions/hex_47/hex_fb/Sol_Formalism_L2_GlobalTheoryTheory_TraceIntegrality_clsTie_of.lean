-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:58:33.692303+00:00
-- url     : https://prove2.me/submissions/41c8c687-c471-4ec5-a294-ac131cddd937

import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Theorems.hex_35.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_latT_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word)
    (hF : ∀ i ≤ D.R.m, FramesStep D u i) (hP : ClauseP D u) : Formalism.MainNotions.flipTwoThree.ClsTie D u :=
  ⟨fun i hi => ⟨fun c => latT_step X u i hi c, hF i hi⟩, hP⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
