-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_diagEnergy_const_e86b17b65b5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:52.887898+00:00
-- url     : https://prove2.me/submissions/f950440d-ee39-416a-9147-ff35139e64c6

import Mathlib
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_94.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyCocycle
import Definitions.hex_c9.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyDiagonal
import Theorems.hex_af.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_cxHessian_add_const_c17f1baafed8
import Theorems.hex_37.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_maDensity_congr_6fc2ebc19f8e
import Theorems.hex_b4.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyDiagonalAlt_hermChartPot_const_2ae5083039bf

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
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt
namespace GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt
theorem _root_.solution {e : ℕ} {c : ℝ} (hc : 0 < c) :
    diagEnergy (fun _ : Fin (e + 1) => c) =
      (e + 1) * (1 / 2 * Real.log c) * chartMass (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) := by
  have hpot : hermChartPot (Matrix.diagonal fun _ : Fin (e + 1) => (c : ℂ)) =
      fun y => hermChartPot (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) y + 1 / 2 * Real.log c :=
    funext (hermChartPot_const hc)
  have hk : ∀ k, chartMixedEnergy (Matrix.diagonal fun _ : Fin (e + 1) => (c : ℂ)) 1 k =
      1 / 2 * Real.log c * chartMass (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ) := by
    intro k
    have hd : ∀ y, maDensity (fun j : Fin e => if (j : ℕ) < k then
        hermChartPot (Matrix.diagonal fun _ : Fin (e + 1) => (c : ℂ))
        else hermChartPot (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ)) y =
        maDensity (fun _ : Fin e => hermChartPot (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ)) y := by
      refine maDensity_congr _ _ fun j => ?_
      split_ifs
      · rw [hpot, cxHessian_add_const]
      · rfl
    unfold chartMixedEnergy chartMass
    simp_rw [hd]
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [hpot]
    ring
  unfold diagEnergy
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.ChartEnergyDiagonalAlt
