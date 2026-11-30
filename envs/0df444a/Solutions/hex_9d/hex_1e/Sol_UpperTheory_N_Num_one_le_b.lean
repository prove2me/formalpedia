-- Prove2me | solution 1 for UpperTheory.N.Num.one_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:16:19.106645+00:00
-- url     : https://prove2.me/submissions/e3d56a8d-f708-4150-beae-1d3dccb84c50

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Theorems.hex_22.hex_6f.Thm_UpperTheory_N_Num_one_le_L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}
namespace UpperTheory.N.Num
theorem _root_.solution (L : SizeData₂ D) : 1 ≤ L.sc.b := Real.one_le_exp (by linarith [one_le_L L])
end UpperTheory.N.Num
