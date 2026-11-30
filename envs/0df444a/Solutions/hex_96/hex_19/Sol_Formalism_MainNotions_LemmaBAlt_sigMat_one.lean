-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.sigMat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:29:50.327374+00:00
-- url     : https://prove2.me/submissions/4e8a691f-d7e5-44a4-8248-cf9b1cc8503c

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_bf.hex_83.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_eq_map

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
theorem _root_.solution (s : ℤ) : sigMat p f O (1 : Matrix (Fin k) (Fin k) (WF p f)) s = 1 := by
  rw [sigMat_eq_map]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end Formalism.MainNotions.LemmaBAlt
