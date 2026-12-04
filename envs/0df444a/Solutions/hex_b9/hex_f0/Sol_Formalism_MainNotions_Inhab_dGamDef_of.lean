-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.dGamDef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:28:41.938539+00:00
-- url     : https://prove2.me/submissions/b3e1aeda-5138-4ef2-866a-548876ca0e9a

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (h : ∀ u μ, (D.chTw u μ).DGam = (D.mem D.u₀).C.DGam) : DGamDef D :=
  fun u μ => ⟨fun u' μ' i hi c => by
    rw [h u μ, ← h u' μ']
    exact (D.chTw u' μ').dvd_DGam i hi c, h u μ⟩
end Formalism.MainNotions.Inhab
