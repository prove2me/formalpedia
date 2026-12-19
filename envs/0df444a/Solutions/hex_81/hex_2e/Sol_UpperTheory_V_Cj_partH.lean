-- Prove2me | solution 1 for UpperTheory.V.Cj.partH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:10:29.621496+00:00
-- url     : https://prove2.me/submissions/1b5ed414-cc9c-4a86-8a4b-06de4a693247

import Definitions.hex_0e.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ExactSub
import Definitions.hex_2f.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_FrameEx
import Definitions.hex_ee.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_OneReal
import Definitions.hex_2d.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_HarmSub
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_HarmSS
import Definitions.hex_e5.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_HodgeEx
import Definitions.hex_f5.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CharOf
import Definitions.hex_c7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_AutOf
import Definitions.hex_97.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_PartH
import Theorems.hex_2d.hex_25.Thm_UpperTheory_V_Cj_H_autOf
import Theorems.hex_dc.hex_8c.Thm_UpperTheory_V_Cj_H_charOf
import Theorems.hex_97.hex_56.Thm_UpperTheory_V_Cj_H_harmSS
import Theorems.hex_be.hex_4a.Thm_UpperTheory_V_Cj_H_harmSub
import Theorems.hex_93.hex_39.Thm_UpperTheory_V_Cj_H_hodgeEx
import Theorems.hex_5a.hex_91.Thm_UpperTheory_V_Cj_H_partH_of
import Theorems.hex_a4.hex_eb.Thm_UpperTheory_V_Cj_exactSub
import Theorems.hex_46.hex_55.Thm_UpperTheory_V_Lit_Bor_frameEx
import Theorems.hex_d8.hex_fc.Thm_UpperTheory_V_Lit_Bor_oneReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Cj
theorem _root_.solution : UpperTheory.V.Cj.PartH :=
  UpperTheory.V.Cj.H.partH_of UpperTheory.V.Cj.exactSub UpperTheory.V.Lit.Bor.frameEx UpperTheory.V.Lit.Bor.oneReal UpperTheory.V.Cj.H.harmSub
    UpperTheory.V.Cj.H.harmSS UpperTheory.V.Cj.H.hodgeEx UpperTheory.V.Cj.H.charOf UpperTheory.V.Cj.H.autOf
end UpperTheory.V.Cj
