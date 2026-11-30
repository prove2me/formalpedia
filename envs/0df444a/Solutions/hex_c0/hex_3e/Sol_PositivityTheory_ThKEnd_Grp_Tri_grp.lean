-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.Tri.grp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:08:46.061891+00:00
-- url     : https://prove2.me/submissions/7730cb57-3818-414d-8ace-efcd69e3bd41

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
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

theorem solution {x y : Matrix n n R} (hx : Tri e f (x - 1)) (hy : Tri e f (y - 1)) :
    Tri e f (x * y - 1) ∧ (x * y - 1) * f = (x - 1) * f + (y - 1) * f := by
  have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · rw [e]; exact ((hx.mul hy).add hx).add hy
  · rw [e, Matrix.add_mul, Matrix.add_mul, hx.mf hy, zero_add]

