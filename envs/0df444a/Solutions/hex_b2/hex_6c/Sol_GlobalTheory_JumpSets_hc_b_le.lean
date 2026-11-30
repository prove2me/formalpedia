-- Prove2me | solution 1 for GlobalTheory.JumpSets.hc_b_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:19:10.577481+00:00
-- url     : https://prove2.me/submissions/35f294b8-1894-40e3-930b-de628aa45a07

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_98.hex_55.Thm_P2M_GlobalTheory_JumpSets_hc_b_mono__839e30ff3836

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.JumpSets
theorem _root_.solution (i i' : Fin R.m) (h : i.1 ≤ i'.1) : P.b i ≤ P.b i' := by
  rcases Nat.lt_or_ge i.1 i'.1 with h' | h'
  · exact le_of_lt (hc_b_mono' P i i' h')
  · exact le_of_eq (congrArg P.b (Fin.ext (by omega)))
end GlobalTheory.JumpSets
