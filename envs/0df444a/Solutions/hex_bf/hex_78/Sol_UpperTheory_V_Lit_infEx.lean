-- Prove2me | solution 1 for UpperTheory.V.Lit.infEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:40:58.885807+00:00
-- url     : https://prove2.me/submissions/95b34054-c5d3-4d95-b671-66e35a858327

import Definitions.hex_1e.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ArthurClozelDescent
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Definitions.hex_ab.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymmetricAdjointFrobenius_InfEx
import Theorems.hex_a8.hex_19.Thm_UpperTheory_V_TR_Cen_exists_hasInfChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Lit
theorem _root_.solution :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Lit.InfEx :=
  fun _ _ _ _ _ _ π v => UpperTheory.V.TR.Cen.exists_hasInfChar π v
end UpperTheory.V.Lit
