-- Prove2me | solution 1 for Formalism.L2.Pj.exists_par_pins_of_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:58.639583+00:00
-- url     : https://prove2.me/submissions/fa767250-2f59-496b-9d62-3db5a57a577a

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_5d.hex_39.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParPinsOfRec
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_8e.hex_0f.Thm_Formalism_L2_Pj_datInt_of
import Theorems.hex_9a.hex_49.Thm_Formalism_L2_Pj_efW_unimod_of
import Theorems.hex_0c.hex_bc.Thm_Formalism_L2_Pj_exists_parameter_conditions
import Theorems.hex_0c.hex_49.Thm_Formalism_L2_Pj_latW_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (hF : OFull D) (hz : OZeta D) (hN : ReciprocityTheory.ChartRestriction.G.Geo.Tor.N1ab) :
    ∃ Q : Par D, Q.Pins :=
  exists_parameter_conditions D hF hz (fun j hj => ⟨datInt_of Formalism.IndefR.Fin.factPrincipalDatum D j,
    ⟨efW_unimod_of Formalism.IndefR.Fin.factPrincipalDatum D j _, latW_rank D j hj, datDom_holds D j hj _⟩⟩) hN
end Formalism.L2.Pj
