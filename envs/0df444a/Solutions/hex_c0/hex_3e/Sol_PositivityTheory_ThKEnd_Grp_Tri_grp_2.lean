-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Grp.Tri.grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:57:23.570265+00:00
-- url     : https://prove2.me/submissions/32665d0a-fa0c-44c4-8302-359405d10916

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}
namespace PositivityTheory.ThKEnd.Grp
namespace Tri
theorem _root_.solution {x y : Matrix n n R} (hx : Tri e f (x - 1)) (hy : Tri e f (y - 1)) :
    Tri e f (x * y - 1) ∧ (x * y - 1) * f = (x - 1) * f + (y - 1) * f := by
  rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
  exact ⟨(hx.add hy).add (hx.mul hy), by rw [Matrix.add_mul, hx.mf hy, add_zero, Matrix.add_mul]⟩
end Tri
end PositivityTheory.ThKEnd.Grp
