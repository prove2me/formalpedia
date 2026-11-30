-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.instance_of_open_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:36:52.878139+00:00
-- url     : https://prove2.me/submissions/d084607a-2c1f-4b00-b2f0-02bcec96f033

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_e3.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_mna_finite
import Theorems.hex_18.hex_b8.Thm_Formalism_MainNotions_G_LatticeSystems_mna_free
import Theorems.hex_2a.hex_01.Thm_Formalism_MainNotions_G_LatticeSystems_counting_statement_of_block_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) (hA : admitted D G) (hR : RemainingCountingStatement G) : Conclusion1 D G :=
  have hfin : Module.Finite G.O G.Mna := mna_finite G hA.2.1
  counting_statement_of_block_form D G hA hR hfin (fun v => mna_free G v)
end Formalism.MainNotions.G.LatticeSystems
