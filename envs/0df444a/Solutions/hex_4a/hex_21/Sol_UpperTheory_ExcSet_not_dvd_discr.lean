-- Prove2me | solution 1 for UpperTheory.ExcSet.not_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:55.636403+00:00
-- url     : https://prove2.me/submissions/577f97b8-a855-4ed2-b9f8-4afa0976a519

import Mathlib
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Definitions.hex_06.hex_17.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExcSet
import Theorems.hex_c2.hex_c1.Thm_UpperTheory_ExcSet_mem_ramSet_of_dvd
import Theorems.hex_b7.hex_cc.Thm_UpperTheory_ExcSet_ramSet_subset_excSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open UpperTheory UpperTheory.ExcSet
namespace UpperTheory.ExcSet
theorem _root_.solution (D : D7) {l : ℕ} (hl : l.Prime) (hS : l ∉ Formalism.MainNotions.JumpSetsAlt.excSet D) :
    ¬ ((l : ℕ) : ℤ) ∣ NumberField.discr D.host.E := fun h =>
  hS (ramSet_subset_excSet D (mem_ramSet_of_dvd D hl (D.host.der.discr_primes.1 l hl h)))
end UpperTheory.ExcSet
