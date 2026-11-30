-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.degUS_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:19.192162+00:00
-- url     : https://prove2.me/submissions/a0592511-3ae0-4284-9aed-dc9de685432d

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible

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
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {ι : Type} (LL : LiftLetters ι) (r : ℕ) (v : ι × Fin k) :
    degUS LL r (Finsupp.single v 1) =
      if (LL.vec v.1 = true ∧ r ≤ v.2.val) ∨ (LL.vec v.1 = false ∧ v.2.val < r) then 1 else 0 := by
  rw [degUS_eq_sum_ite, Finsupp.sum_single_index]
  all_goals (split_ifs <;> rfl)
end Formalism.MainNotions.LemmaBAlt
