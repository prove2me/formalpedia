-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.Dat.vec_of_rise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:30.364768+00:00
-- url     : https://prove2.me/submissions/2616b95c-84e0-4fa4-b7b3-df1c625ec23e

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
open Formalism.MainNotions.LemmaBAlt.B2.Dat
variable {N : ℕ} (d : Dat N r K σ R wv) (c : ℤ)
namespace Formalism.MainNotions.LemmaBAlt.B2.Dat
theorem _root_.solution {j : ℕ} (h : d.hs j < d.hs (j + 1)) : d.vec j = true := by
  have hst := d.hstep j
  by_contra hv
  rw [if_neg hv] at hst
  omega
end Formalism.MainNotions.LemmaBAlt.B2.Dat
