-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.exterior_contraction_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:53:58.009276+00:00
-- url     : https://prove2.me/submissions/3a9d353d-acfe-4b37-8056-6b5849a2e233

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero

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
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (m : Fin n) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    exteriorContraction P m K J = if m ∈ J then 0 else exteriorSign P J m * K (insert m J) := rfl
end Formalism.MainNotions.LemmaBAlt
