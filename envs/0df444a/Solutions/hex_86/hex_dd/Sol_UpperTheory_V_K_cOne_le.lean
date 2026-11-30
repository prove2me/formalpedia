-- Prove2me | solution 1 for UpperTheory.V.K.cOne_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:55:45.448314+00:00
-- url     : https://prove2.me/submissions/9f86e341-bea3-443d-b359-700f84cb6881

import Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Theorems.hex_f1.hex_92.Thm_UpperTheory_V_K_two_mul_cOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K
namespace UpperTheory.V.K
theorem _root_.solution (m : ℕ) : cOne m ≤ m * (m + 3) := by
  have := two_mul_cOne m
  nlinarith [Nat.zero_le m, Nat.zero_le (m * m)]
end UpperTheory.V.K
