-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:59:08.086677+00:00
-- url     : https://prove2.me/submissions/82e8717a-ecce-4e49-a3a4-e0781e3333b6

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution (s : T) : fstEmb (X ⟨(), s⟩ : MRing (dualBlocks T)) = graphFirst s := by
  simp [fstEmb, graphFirst]
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
