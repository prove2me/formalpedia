-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutChain_hessC_comp_551eff1ca1de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:41.750839+00:00
-- url     : https://prove2.me/submissions/ecf24ce1-491e-41a8-9872-0314903a5b74

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_34.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HessCCompPluri_fderiv_fderiv_comp_apply_52a7820e256e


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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutChain
namespace GroundTheory.Heights₂.Heights.SliceCutChain
theorem _root_.solution {D : ℕ} (ρ : ℝ → ℝ) (ψ : (Fin D → ℂ) → ℝ) (y : Fin D → ℂ)
    (hρ : ContDiffAt ℝ 2 ρ (ψ y)) (hψ : ContDiffAt ℝ 2 ψ y) :
    hessC (fun w => ρ (ψ w)) y =
      ((deriv ρ (ψ y) - deriv (deriv ρ) (ψ y) * ψ y : ℝ) : ℂ) • hessC ψ y +
        ((deriv (deriv ρ) (ψ y) : ℝ) : ℂ) • hessC (fun w => ψ w ^ 2 / 2) y := by
  have hQ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 2 / 2) (ψ y) :=
    ((contDiff_id.pow 2).div_const 2).contDiffAt
  have hd1 : deriv (fun t : ℝ => t ^ 2 / 2) = fun t => t := by
    funext t
    rw [((hasDerivAt_pow 2 t).div_const 2).deriv]
    norm_num
  have key := HessCCompPluri.fderiv_fderiv_comp_apply hρ hψ
  have keyQ := HessCCompPluri.fderiv_fderiv_comp_apply hQ hψ
  simp only [hd1, deriv_id'', one_mul] at keyQ
  ext i j
  simp only [hessC, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [key, keyQ]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.SliceCutChain
