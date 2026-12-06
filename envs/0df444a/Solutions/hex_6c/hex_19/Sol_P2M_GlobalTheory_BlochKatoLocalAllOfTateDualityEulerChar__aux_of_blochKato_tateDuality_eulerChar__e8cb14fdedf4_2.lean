-- Prove2me | solution 2 for P2M_GlobalTheory_BlochKatoLocalAllOfTateDualityEulerChar__aux_of_blochKato_tateDuality_eulerChar__e8cb14fdedf4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:17:07.161057+00:00
-- url     : https://prove2.me/submissions/4118c6a3-d261-4591-ab84-c7ebba8699ef

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_aa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllPrimesOfBlochKato
import Definitions.hex_0c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerChar
import Theorems.hex_c2.hex_e1.Thm_GlobalTheory_BlochKatoLocalOfHyp_blochKatoLocal_allPrimes_of_blochKato


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.BlochKatoLocalAllOfTateDualityEulerChar₂
namespace GlobalTheory.BlochKatoLocalAllOfTateDualityEulerChar₂
theorem _root_.solution :
    GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
      ∀ D : D7, LocalSituation.Conclusion5 D :=
  GlobalTheory.BlochKatoLocalOfHyp.blochKatoLocal_allPrimes_of_blochKato
end GlobalTheory.BlochKatoLocalAllOfTateDualityEulerChar₂
