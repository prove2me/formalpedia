-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloud_maps_of_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:16:41.872264+00:00
-- url     : https://prove2.me/submissions/53fede0d-80e0-4071-9cd8-5847ba0c3712

import Definitions.hex_81.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity
import Definitions.hex_ac.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfWtPQCast
import Definitions.hex_3f.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudA
import Definitions.hex_86.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudB
import Definitions.hex_a7.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudC
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_cb.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TheoremIOfTwoLetterClausesContraction
import Theorems.hex_bf.hex_e2.Thm_Formalism_MainNotions_flipOneThree_Pf_cloudIso
import Theorems.hex_20.hex_36.Thm_Formalism_MainNotions_flipOneThree_Pf_cloudOne_of
import Theorems.hex_26.hex_3e.Thm_Formalism_MainNotions_flipOneThree_Pf_restCloudLat_of
import Theorems.hex_bc.hex_f6.Thm_Formalism_MainNotions_flipOneThree_Pf_restCloudMaps_of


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
theorem _root_.solution (hQ : ContractionStandardLattice) (hCD : CartanDomain) (hCO : CartanOnto) (hIncl : DualHeightInclusion) : RestCloudMaps :=
  restCloudMaps_of (restCloudLat_of (cloudOne_of hQ) hCO (cloudIso hCD hCO)) hIncl
end Formalism.MainNotions.flipOneThree.Pf
