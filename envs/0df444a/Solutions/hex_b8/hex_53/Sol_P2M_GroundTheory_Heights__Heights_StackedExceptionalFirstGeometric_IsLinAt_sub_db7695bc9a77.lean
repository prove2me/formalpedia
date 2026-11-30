-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:43.957355+00:00
-- url     : https://prove2.me/submissions/4481a091-c543-41b5-82f7-40a0c1e808f0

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
namespace IsLinAt
theorem _root_.solution {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} {f g : MRing (dualBlocks T)}
    {v w : Fin i → K} (hf : IsLinAt b' f v) (hg : IsLinAt b' g w) : IsLinAt b' (f - g) (v - w) := by
  rw [IsLinAt, map_sub, hf, hg, map_sub, map_sub, sub_mul]
end IsLinAt
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
