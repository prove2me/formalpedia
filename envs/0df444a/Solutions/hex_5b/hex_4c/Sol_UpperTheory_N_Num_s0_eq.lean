-- Prove2me | solution 1 for UpperTheory.N.Num.s0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:06.649391+00:00
-- url     : https://prove2.me/submissions/f714da6a-53fd-4cd9-9289-5553e8495d45

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Theorems.hex_ac.hex_b4.Thm_UpperTheory_N_Num_factorization_condN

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
theorem _root_.solution (i : D.nd.Loc) (hs : D.nd.l i ∈ D.host.small) (h2 : D.nd.l i ≠ 2) :
    D.nd.s0 i = max 1 (D.host.condN.factorization (D.nd.l i)) := by
  rw [D.nd.restNLevelExponent_of_odd i h2, factorization_condN D hs]
end UpperTheory.N.Num
