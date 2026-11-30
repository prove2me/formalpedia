-- Prove2me | solution 1 for GlobalTheory.FockSeq.mfact_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:20.139806+00:00
-- url     : https://prove2.me/submissions/58d5c93c-3722-426b-aff6-e180c43cf0a5

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}
namespace GlobalTheory.FockSeq
theorem _root_.solution (α : σ →₀ ℕ) : 0 < mfact α := by
  unfold mfact Finsupp.prod
  exact Finset.prod_pos fun l _ => Nat.factorial_pos (α l)
end GlobalTheory.FockSeq
