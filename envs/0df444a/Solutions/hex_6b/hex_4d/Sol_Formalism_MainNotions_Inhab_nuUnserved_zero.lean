-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.nuUnserved_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:14:12.152179+00:00
-- url     : https://prove2.me/submissions/e5de472d-1ed6-4f49-b421-603b7324fe0c

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_67.hex_87.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNew
import Theorems.hex_29.hex_6b.Thm_Formalism_MainNotions_Inhab_locLe_of_subsingleton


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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) [∀ u, Subsingleton (D.div.Nu u).V] :
    NuUnserved X K := fun _ _ _ _ => ⟨locLe_of_subsingleton _ _ _ _, locLe_of_subsingleton _ _ _ _⟩
end Formalism.MainNotions.Inhab
