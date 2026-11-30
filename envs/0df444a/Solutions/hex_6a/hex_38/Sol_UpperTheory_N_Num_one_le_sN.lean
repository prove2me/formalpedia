-- Prove2me | solution 1 for UpperTheory.N.Num.one_le_sN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:29.879234+00:00
-- url     : https://prove2.me/submissions/823a8028-2c1f-468a-8255-86a7f4b644f5

import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {l N h : ℕ} {y : ℝ}
namespace UpperTheory.N.Num
theorem _root_.solution (l N : ℕ) : 1 ≤ sN l N := le_max_left _ _
end UpperTheory.N.Num
