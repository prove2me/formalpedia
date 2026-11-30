-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.ar0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:01.023051+00:00
-- url     : https://prove2.me/submissions/b3339700-87ff-4b93-9e19-d6d76e70ef08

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
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution {d d' w om : ℕ} (h : d' ≤ d) (hw : w ≤ om) : d' * w ≤ d * (om + 1) := Nat.mul_le_mul h (by omega)
end Formalism.MainNotions.LemmaBAlt.B2
