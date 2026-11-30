-- Prove2me | solution 1 for Formalism.HN.polygon_slope_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T03:33:09.894846+00:00
-- url     : https://prove2.me/submissions/5329ca32-75d2-44f5-9a28-f1fc06adb639

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_56.hex_bd.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermod
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Theorems.hex_33.hex_d4.Thm_Formalism_HN_hnSum_of
import Theorems.hex_5d.hex_6b.Thm_Formalism_HN_degree_supermodular
import Theorems.hex_5c.hex_cf.Thm_Formalism_HN_saturation_basic_properties
import Theorems.hex_70.hex_a9.Thm_Formalism_HN_slope_characterization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.HN
universe u v w x
namespace Formalism.HN
theorem _root_.solution : HNSum :=
  hnSum_of degree_supermodular slope_characterization saturation_basic_properties
end Formalism.HN
