-- Prove2me | solution 1 for Formalism.BasicNotions.DGamDef.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:10.195718+00:00
-- url     : https://prove2.me/submissions/f4398810-11b8-4a1a-88a0-e0b75a500e98

import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators
namespace Formalism.BasicNotions
namespace DGamDef
theorem _root_.solution {D : D7} (h : DGamDef D) (u u' : D.what₂.Word) (μ : D.what₂.Tup) :
    (D.chTw u' μ).DGam = (D.mem u).C.DGam := by
  rw [← D.memberColumns_twistedChain_base u]
  exact (h u' μ).2.trans (h u D.what₂.mu0).2.symm
end DGamDef
end Formalism.BasicNotions
