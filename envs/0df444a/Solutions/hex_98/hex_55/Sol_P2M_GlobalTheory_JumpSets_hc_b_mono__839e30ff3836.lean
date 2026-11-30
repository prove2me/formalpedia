-- Prove2me | solution 1 for P2M_GlobalTheory_JumpSets_hc_b_mono__839e30ff3836
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:06:51.37527+00:00
-- url     : https://prove2.me/submissions/f973da69-cafa-41e3-9c87-92c4ce5df9cf

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_JumpSets_hc_b_mono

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
theorem _root_.solution (i i' : Fin R.m) (h : i.1 < i'.1) : P.b i < P.b i' :=
  hc_b_mono P i.1 i'.1 i.2 i'.2 h
end GlobalTheory.JumpSets
