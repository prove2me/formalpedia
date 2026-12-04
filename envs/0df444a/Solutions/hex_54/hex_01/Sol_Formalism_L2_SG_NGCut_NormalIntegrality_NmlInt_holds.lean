-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalIntegrality.NmlInt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:22.933335+00:00
-- url     : https://prove2.me/submissions/4d429f6d-bc1c-4e50-9728-fb0b31fb5589

import Mathlib
import Definitions.hex_6c.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FramesMem
import Definitions.hex_16.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlLineHolds
import Definitions.hex_d3.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlIntHolds
import Theorems.hex_1b.hex_d7.Thm_Formalism_L2_SG_NGCut_NormalIntegrality_nmlInt_of
import Theorems.hex_b6.hex_c2.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_line_occ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalIntegrality
namespace Formalism.L2.SG.NGCut.NormalIntegrality
theorem _root_.solution : Formalism.L2.SG.NGCut.NormalVectorPairings.NmlInt :=
  nmlInt_of fun _ _ Y _ _ t0 t h0 h hR hG hT hT' =>
    ⟨(Formalism.L2.SG.NGCut.NormalVectorPairings.line_occ Y t0 t h0 h hR hG hT hT').1.1,
      (Formalism.L2.SG.NGCut.NormalVectorPairings.line_occ Y t0 t h0 h hR hG hT hT').2.1⟩
end Formalism.L2.SG.NGCut.NormalIntegrality
