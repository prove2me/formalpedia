-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.sixteen_sq_lt_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:17:05.547437+00:00
-- url     : https://prove2.me/submissions/c64f4f50-d0d3-4f4c-ada0-96803a62b63e

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_25.hex_76.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRankBound
import Theorems.hex_5c.hex_b7.Thm_DiscreteGroups_sglob_DzType_big_of_le_nV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (D : Formalism.BasicNotions.D7) (k : Fin 2) : 16 * D.R.r ^ 2 < D.host.g k :=
  big_of_le_nV D k (by unfold Formalism.BasicNotions.Ranks.nV; omega)
end DiscreteGroups.sglob.DzType
