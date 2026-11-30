-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.exists_Tev_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:35:33.466822+00:00
-- url     : https://prove2.me/submissions/5079eff4-c8f6-4cb0-84d7-deb9154fe2fc

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
import Theorems.hex_bf.hex_32.Thm_Formalism_MainNotions_LemmaBAlt_eval_Tev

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
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution [Infinite F] (hd2 : ∀ c a, dcd c = some a → c = e a) (x : MvPolynomial (Fin N × Fin k) F)
    (hx : x ≠ 0) : ∃ y, Tev dcd y x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hx
  apply MvPolynomial.funext
  intro z
  rw [← eval_Tev e dcd hd2 z x, hcon z, map_zero, map_zero]
end Formalism.MainNotions.LemmaBAlt
