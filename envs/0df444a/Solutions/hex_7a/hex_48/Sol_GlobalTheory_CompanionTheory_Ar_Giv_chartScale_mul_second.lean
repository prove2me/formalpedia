-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chartScale_mul_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:11:19.258073+00:00
-- url     : https://prove2.me/submissions/a7198ad2-b861-470e-aa46-9e1247d4c3c5

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Theorems.hex_58.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_mul_first
import Theorems.hex_a5.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_latCombo_equivFun
import Theorems.hex_21.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_chartMap_eq_zero_8731551ff692
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_4d.hex_df.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_isUnit_first_6741e4a8b964
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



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
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (v u : T) (ω : 𝓞 K)
    {φ φ' : dualLattice F} (h : (φ' : Fin i → K) = algebraMap (𝓞 K) K ω • (φ : Fin i → K)) :
    chartScale b' a v u ω * chartSecond b b' a v u φ = chartSecond b b' a v u φ' := by
  have q := (quadRel K i F' T b' a).2 (scaleCoord b' v ω) (b.equivFun φ) (Pi.single v 1) (b.equivFun φ') (by
    intro x
    rw [latCombo_equivFun b b' hab, latCombo_equivFun b b' hab, latCombo_scaleCoord, latCombo_single, h]
    simp only [smul_dotProduct, smul_eq_mul]
    ring)
  have h0 := chartMap_eq_zero b' a v u q
  rw [map_sub, map_mul (excChartMap b' a v u), map_mul (excChartMap b' a v u), graphFirstForm_single, sub_eq_zero,
    ← chartScale_mul_first b' a v u ω (latCombo_scaleCoord b' v ω)] at h0
  refine (isUnit_first b' a v u).mul_left_cancel ?_
  show _ * (_ * excChartMap b' a v u (graphSecondForm (b.equivFun φ))) =
    _ * excChartMap b' a v u (graphSecondForm (b.equivFun φ'))
  rw [← h0]
  ring
end GlobalTheory.CompanionTheory.Ar.Giv
