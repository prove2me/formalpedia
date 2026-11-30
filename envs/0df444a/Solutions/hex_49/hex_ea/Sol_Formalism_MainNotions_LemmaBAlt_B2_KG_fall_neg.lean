-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.KG_fall_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:01.938902+00:00
-- url     : https://prove2.me/submissions/4606d936-09c1-4b31-a3f6-779cc96fe18c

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
theorem _root_.solution (hc : ¬ 1 ≤ c) (h : hs (j + 1) < hs j) : KG c hs x (j + 1) = wedgeR (x j) (KG c hs x j) := by
  show colStep c (hs j) (hs (j + 1)) (x j) (KG c hs x j) = _
  rw [colStep, if_neg (by omega), if_pos h, if_neg hc]
end Formalism.MainNotions.LemmaBAlt.B2
