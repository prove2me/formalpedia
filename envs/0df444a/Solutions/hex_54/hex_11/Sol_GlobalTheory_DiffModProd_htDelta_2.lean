-- Prove2me | solution 2 for GlobalTheory.DiffModProd.htDelta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:51.523484+00:00
-- url     : https://prove2.me/submissions/2eb9c5ea-a061-45aa-ac00-f12d667fe7c4

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_48.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodModKLocalGen
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HtDelta
import Theorems.hex_31.hex_21.Thm_GlobalTheory_DiffModProd_finprod_modK_localGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiffModProd
namespace GlobalTheory.DiffModProd
theorem _root_.solution : Formalism.L2.SG.NGHTie.HTDelta := by
  unfold Formalism.L2.SG.NGHTie.HTDelta
  exact finprod_modK_localGen
end GlobalTheory.DiffModProd
