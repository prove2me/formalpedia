-- Prove2me | solution 1 for PI.NormGramAtOrigin.UnitaryGroupMassFormula.hform_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:29:10.578826+00:00
-- url     : https://prove2.me/submissions/b1bcaa81-ab2b-4024-99e7-ef8a07e5c225

import Mathlib
import Definitions.hex_7a.hex_45.Def_Formalism_PeriodIntegrals_NormGramAtOrigin
import Definitions.hex_13.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrthogonalFamilyExistence_ExistsOrthFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.NormGramAtOrigin PI.NormGramAtOrigin.UnitaryGroupMassFormula
open Matrix
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
namespace PI.NormGramAtOrigin.UnitaryGroupMassFormula
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    hform (starRingEnd E) J x y = ∑ j, (∑ i, starRingEnd E (x i) * J i j) * y j := by
  unfold hform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
end PI.NormGramAtOrigin.UnitaryGroupMassFormula
