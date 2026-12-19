-- Prove2me | solution 1 for UpperTheory.V.Af.Nf.smCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:25:41.38791+00:00
-- url     : https://prove2.me/submissions/b976b86a-0e8f-4f55-82d3-a92408c22a54

import Definitions.hex_32.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_CuspCritAlt
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinSmoothContinuous
import Definitions.hex_08.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_SmCont
import Theorems.hex_4f.hex_82.Thm_UpperTheory_eisenstein_smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Af.Nf
theorem _root_.solution :
    UpperTheory.V.Af.Nf.SmCont :=
  UpperTheory.eisenstein_smooth_continuous
end UpperTheory.V.Af.Nf
