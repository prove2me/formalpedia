-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.KG_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:45:06.837043+00:00
-- url     : https://prove2.me/submissions/97930eea-f6ad-4092-bd00-3902326cac07

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit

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
open Formalism.MainNotions.LemmaBAlt.B2
variable {n : ℕ} {P : Type*} [CommRing P] {c : ℤ} {hs : ℕ → ℕ} {x : ℕ → Fin n → P} {j : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (h : hs j = hs (j + 1)) : KG c hs x (j + 1) = KG c hs x j := by
  show colStep c (hs j) (hs (j + 1)) (x j) (KG c hs x j) = _
  rw [colStep, if_neg (by omega), if_neg (by omega)]
end Formalism.MainNotions.LemmaBAlt.B2
