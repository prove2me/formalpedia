-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.hecke_place_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:27:49.640871+00:00
-- url     : https://prove2.me/submissions/302d213c-8326-45c7-914e-f3c42a91794d

import Definitions.hex_11.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaApplyDScale
import Definitions.hex_22.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NmRestNormOfPlace
import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
import Theorems.hex_2c.hex_6e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restSU
import Theorems.hex_1a.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_BU
import Theorems.hex_4e.hex_45.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_brClass
import Theorems.hex_a8.hex_36.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_brNum
import Theorems.hex_da.hex_ef.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_brScale
import Theorems.hex_8f.hex_2d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_restNorm_of_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p) (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hG : RestGc p) (hJ : ea_BrJet X) : RestBU X Y D :=
  fun hA v j hj i hi =>
    ea_BU D Y (nm_restNorm_of_place Y v) (ea_restSU X Y hG) hJ (ea_brScale X) (ea_brClass X) (ea_brNum X) hA v j hj i hi
end Formalism.MainNotions.FormalGroupSystem.Pf
