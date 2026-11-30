-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_zero_d26033623c82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:19.276021+00:00
-- url     : https://prove2.me/submissions/97385b8c-0f45-42e6-aea9-96e312394b0b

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
theorem _root_.solution {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')}
    {f : MRing (dualBlocks T)} (hf : IsLinAt b' f 0) : f ∈ dualIdeal b' := by
  show f ∈ RingHom.ker (mConeMap (dualLatticeCoord b'))
  rw [RingHom.mem_ker]
  rw [IsLinAt, map_zero, C_0, zero_mul] at hf
  exact hf
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
