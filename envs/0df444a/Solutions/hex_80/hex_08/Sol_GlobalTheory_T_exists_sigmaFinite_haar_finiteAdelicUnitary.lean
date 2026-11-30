-- Prove2me | solution 1 for GlobalTheory.T.exists_sigmaFinite_haar_finiteAdelicUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:20.492161+00:00
-- url     : https://prove2.me/submissions/90e35415-2d7a-4f44-bcd1-814f8daad6ed

import Mathlib
import Definitions.hex_29.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitary
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_e5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement
import Theorems.hex_78.hex_01.Thm_GlobalTheory_CongTop_exists_haar_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst), ∃ μf : Measure I.Gf, μf.IsHaarMeasure ∧ SigmaFinite μf := by
  first | exact @GlobalTheory.CongTop.exists_haar_sigmaFinite | exact GlobalTheory.CongTop.exists_haar_sigmaFinite | (intros; apply GlobalTheory.CongTop.exists_haar_sigmaFinite <;> assumption)
end _root_.GlobalTheory.T
