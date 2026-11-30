-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.img_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:34:09.69961+00:00
-- url     : https://prove2.me/submissions/31f67d51-f89a-4927-8781-10ceea6d8995

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero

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
variable {k : ℕ} {A : Type*} [CommRing A]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (m : Matrix (Fin k) (Fin k) A) : img m ∅ = extOne := by
  rw [img, dif_neg Finset.not_nonempty_empty]
end Formalism.MainNotions.LemmaBAlt
