-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.size_of_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:56.831954+00:00
-- url     : https://prove2.me/submissions/c193652b-9b77-4ba4-9fd1-c48440b6ceb2

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {n N : ℕ} {LL : Letters (Fin N)} {b : Fin N → ℕ} (P : PPath n N LL b) (i : Fin N) :
    (b i : ℤ) = if LL.vec i then ∑ a, P.mu i.succ a - ∑ a, P.mu i.castSucc a
      else ∑ a, P.mu i.castSucc a - ∑ a, P.mu i.succ a := by
  have := P.step i
  split_ifs at this ⊢ with hv
  · rw [← this.2.2, Finset.sum_sub_distrib]
  · rw [← this.2.2, Finset.sum_sub_distrib]
end Formalism.MainNotions.LemmaBAlt
