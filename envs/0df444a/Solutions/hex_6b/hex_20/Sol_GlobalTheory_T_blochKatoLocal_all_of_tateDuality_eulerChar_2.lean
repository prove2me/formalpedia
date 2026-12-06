-- Prove2me | solution 2 for GlobalTheory.T.blochKatoLocal_all_of_tateDuality_eulerChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:22:29.858486+00:00
-- url     : https://prove2.me/submissions/a0f3f712-eda8-4c54-b25d-65dc8f749f45

import Mathlib
import Definitions.hex_0c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerChar
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Theorems.hex_6c.hex_19.Thm_P2M_GlobalTheory_BlochKatoLocalAllOfTateDualityEulerChar__aux_of_blochKato_tateDuality_eulerChar__e8cb14fdedf4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, LocalSituation.Conclusion5 D := by
  first | exact @GlobalTheory.BlochKatoLocalAllOfTateDualityEulerChar₂.aux_of_blochKato_tateDuality_eulerChar₂ | exact GlobalTheory.BlochKatoLocalAllOfTateDualityEulerChar₂.aux_of_blochKato_tateDuality_eulerChar₂ | (intros; apply GlobalTheory.BlochKatoLocalAllOfTateDualityEulerChar₂.aux_of_blochKato_tateDuality_eulerChar₂ <;> assumption)
end _root_.GlobalTheory.T
