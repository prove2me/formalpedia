-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chartScale_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:43.393442+00:00
-- url     : https://prove2.me/submissions/5d1a5530-ebb6-4909-be62-a47d515e603c

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Theorems.hex_58.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_mul_first
import Theorems.hex_8a.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartMap_firstForm_mul
import Theorems.hex_41.hex_16.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_latCombo_5d77b9845298
import Theorems.hex_4d.hex_df.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_isUnit_first_6741e4a8b964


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
  {F F' : HermLattice K i}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (v u : T) {ω : 𝓞 K}
    (hω : algebraMap (𝓞 K) K ω • (b' v : Fin i → K) ∈ dualLattice F) : chartScale b' a v u ω = 0 := by
  obtain ⟨e, he⟩ := exists_latCombo b b' hab hω
  have h := chartScale_mul_first b' a v u ω he.symm
  rw [chartMap_firstForm_mul] at h
  exact (isUnit_first b' a v u).mul_left_eq_zero.mp h
end GlobalTheory.CompanionTheory.Ar.Giv
