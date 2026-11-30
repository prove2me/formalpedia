-- Prove2me | solution 1 for Formalism.MainNotions.J.pairing_integrality_both_sides
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:42:39.123442+00:00
-- url     : https://prove2.me/submissions/57515fa9-395b-4d46-920a-74cd36efead7

import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Theorems.hex_6a.hex_c8.Thm_Formalism_MainNotions_J_pairTw_of
import Theorems.hex_2a.hex_80.Thm_Formalism_MainNotions_J_pairing_lift_valuation_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (Dx : DivX D) (T : TwForms D) : PairingFromIntegrality D Dx T := fun h6 h6T hp hpT =>
  ⟨fun hD => ⟨fun u w _ => pairing_lift_valuation_bound hD h6 hp u w, fun u μ _ hμ w _ hQ => pairTw_of hD h6T hpT u μ hμ w hQ⟩,
   fun hD => ⟨fun u w _ => pairing_lift_valuation_bound hD h6 hp u w, fun u μ hμ w _ hQ => pairTw_of hD h6T hpT u μ hμ w hQ⟩⟩
end Formalism.MainNotions.J
