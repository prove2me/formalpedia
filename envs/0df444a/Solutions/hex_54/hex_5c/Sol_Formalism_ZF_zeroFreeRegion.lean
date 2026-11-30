-- Prove2me | solution 1 for Formalism.ZF.zeroFreeRegion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:51:18.545795+00:00
-- url     : https://prove2.me/submissions/124ad73b-2417-4ca2-9a0a-685664eef4fa

import Definitions.hex_f6.hex_43.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivBound
import Definitions.hex_96.hex_d9.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZeroFactor
import Definitions.hex_15.hex_5c.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LandauLocalOf
import Definitions.hex_25.hex_f8.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ThreeFourOne
import Definitions.hex_03.hex_58.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivRight
import Definitions.hex_74.hex_95.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaGrowth
import Definitions.hex_61.hex_1a.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaInvBound
import Definitions.hex_db.hex_47.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_SmallHeight
import Definitions.hex_d5.hex_ee.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZeroFreeOf
import Definitions.hex_a7.hex_8e.Def_Formalism_ZeroFreeRegion_FinalZFR
import Theorems.hex_28.hex_6f.Thm_Formalism_ZF_landauLocal
import Theorems.hex_72.hex_31.Thm_Formalism_ZF_classicalZeroFreeRegionOfBounds
import Theorems.hex_e9.hex_69.Thm_Formalism_ZF_growthBound
import Theorems.hex_8d.hex_39.Thm_Formalism_ZF_logDerivBoundRightHalfPlane
import Theorems.hex_bb.hex_b6.Thm_Formalism_ZF_mertensInequality
import Theorems.hex_9b.hex_70.Thm_Formalism_ZF_zeroFreeBoundedHeight
import Theorems.hex_03.hex_3f.Thm_Formalism_ZF_zetaInvBound_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZF
namespace Formalism.ZF
theorem _root_.solution : ZeroFreeRegion :=
  classicalZeroFreeRegionOfBounds mertensInequality logDerivBoundRightHalfPlane growthBound zetaInvBound_statement
    zeroFreeBoundedHeight landauLocal
end Formalism.ZF
