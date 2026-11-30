-- Prove2me | solution 1 for Formalism.ZF.gzPNT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T05:13:26.021656+00:00
-- url     : https://prove2.me/submissions/c5c4529f-2eb0-4bd4-a5b4-fc58ca001b14

import Definitions.hex_a7.hex_8e.Def_Formalism_ZeroFreeRegion_FinalZFR
import Definitions.hex_f6.hex_27.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_SmallHeightLogDeriv
import Definitions.hex_9e.hex_23.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivRegionOf
import Definitions.hex_87.hex_96.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_Perron
import Definitions.hex_3d.hex_83.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_RectDoublePole
import Definitions.hex_90.hex_de.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LaurentAtOne
import Definitions.hex_ca.hex_52.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_RectShiftOf
import Definitions.hex_90.hex_58.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_GzPNTOf
import Definitions.hex_46.hex_59.Def_Formalism_ZeroFreeRegion_LogDerivRegion
import Theorems.hex_cb.hex_7b.Thm_Formalism_ZF_logDerivRegion
import Theorems.hex_24.hex_1c.Thm_Formalism_ZF_rectShift
import Theorems.hex_8d.hex_39.Thm_Formalism_ZF_logDerivBoundRightHalfPlane
import Theorems.hex_af.hex_59.Thm_Formalism_ZF_perron_formula
import Theorems.hex_54.hex_5c.Thm_Formalism_ZF_zeroFreeRegion
import Theorems.hex_25.hex_10.Thm_Formalism_ZF_zetaPrimeSumErrorBoundOfBounds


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
theorem _root_.solution : GzPNT :=
  zetaPrimeSumErrorBoundOfBounds zeroFreeRegion logDerivRegion logDerivBoundRightHalfPlane perron_formula rectShift
end Formalism.ZF
