-- Prove2me | solution 1 for Formalism.MainNotions.N.dimension_input_one_of_bloch_kato
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:50.124137+00:00
-- url     : https://prove2.me/submissions/9bf98c00-979a-4666-8cd6-6ac0d23ce498

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_ab.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_DimensionInputTwoOfBlochKato

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (h : Formalism.MainNotions.LocalSituation.Conclusion5 D) : Formalism.MainNotions.BlochKatoDuality.adm1 D := by
  intro l _ K
  exact (h l K).1
end Formalism.MainNotions.N
