-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chartMap_firstForm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:56.905893+00:00
-- url     : https://prove2.me/submissions/e0895c12-ab07-4e80-abf5-db9cd9205f33

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Theorems.hex_8a.hex_08.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_first_eq_zero_f63140387587


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (v u : T)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (e : T → ℤ) :
    excChartMap b' a v u (graphFirstForm fun s => e s * a s) = 0 := by
  rw [graphFirstForm, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [C_mul, mul_assoc, map_mul (excChartMap b' a v u), first_eq_zero, mul_zero]
end GlobalTheory.CompanionTheory.Ar.Giv
