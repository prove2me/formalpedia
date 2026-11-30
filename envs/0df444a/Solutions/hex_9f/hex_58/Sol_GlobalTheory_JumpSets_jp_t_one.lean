-- Prove2me | solution 1 for GlobalTheory.JumpSets.jp_t_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:01:49.718222+00:00
-- url     : https://prove2.me/submissions/cf322f5a-6af0-4571-8b74-e45a97188490

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts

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
namespace GlobalTheory.JumpSets
theorem _root_.solution {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau} (hF : JFacts L j ρ) : (1 : ℚ) ≤ D.R.t := by
  exact_mod_cast hF.t_pos
end GlobalTheory.JumpSets
