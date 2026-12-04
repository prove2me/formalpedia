-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.restCloudMaps_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:04.151815+00:00
-- url     : https://prove2.me/submissions/53fb9a31-48ff-4fa0-9224-f551c3806eb6

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Theorems.hex_fe.hex_7e.Thm_Formalism_MainNotions_flipOneThree_Pf_contraction_standard_lattice_holds
import Theorems.hex_84.hex_7a.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_maps_of_contraction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hCD : CartanDomain) (hCO : CartanOnto) (hIncl : DualHeightInclusion) : RestCloudMaps :=
  cloud_maps_of_contraction (contraction_standard_lattice_holds hCO) hCD hCO hIncl
end Formalism.MainNotions.flipOneThree.Pf
