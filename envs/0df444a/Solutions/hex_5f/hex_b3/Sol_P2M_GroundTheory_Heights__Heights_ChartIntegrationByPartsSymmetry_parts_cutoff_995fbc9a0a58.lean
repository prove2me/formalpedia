-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_parts_cutoff_995fbc9a0a58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:01:21.718634+00:00
-- url     : https://prove2.me/submissions/ccc5d8d0-cc49-404f-a4df-267f1598aff3

import Mathlib
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_de.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyCocycle
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Theorems.hex_43.hex_39.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradDens_36aac8caa920
import Theorems.hex_c5.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_hasCompactSupport_gradDens_left_c49f34d4969b
import Theorems.hex_7a.hex_eb.Thm_ReciprocityTheory_AnForm_A_gradDensLeibniz_thm
import Theorems.hex_76.hex_e1.Thm_ReciprocityTheory_AnForm_A_parts_thm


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
theorem _root_.solution {n : ℕ} {φ : Fin n → (Fin (n + 1) → ℂ) → ℝ} (hφ : ∀ i, ContDiff ℝ 3 (φ i))
    {ψ u w : (Fin (n + 1) → ℂ) → ℝ} (hψ : ContDiff ℝ 3 ψ) (hψc : HasCompactSupport ψ)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 3 w) :
    Integrable (fun y => ψ y * u y * maDens (Fin.cons w φ) y) ∧
      Integrable (fun y => ψ y * gradDens φ u w y) ∧
      Integrable (fun y => u y * gradDens φ ψ w y) ∧
      ∫ y, ψ y * u y * maDens (Fin.cons w φ) y =
        -(∫ y, ψ y * gradDens φ u w y) - ∫ y, u y * gradDens φ ψ w y := by
  have hv : ContDiff ℝ 3 (fun y => ψ y * u y) := hψ.mul hu
  have hvc : HasCompactSupport (fun y => ψ y * u y) := hψc.mul_right
  have hyp : PartsHyp φ (fun y => ψ y * u y) w Set.univ :=
    ⟨isOpen_univ, hv.contDiffOn, hvc, Set.subset_univ _, hw.contDiffOn, fun i => (hφ i).contDiffOn⟩
  obtain ⟨h1, -, -, h4, -⟩ := parts_thm n φ _ w Set.univ hyp
  have h21 : ∀ i, ContDiff ℝ 2 (φ i) := fun i => (hφ i).of_le (by norm_num)
  have hone : ((1 : ℕ) : WithTop ℕ∞) ≤ 3 := by norm_num
  have hg1 : Integrable (fun y => ψ y * gradDens φ u w y) :=
    (hψ.continuous.mul (continuous_gradDens h21 (hu.of_le hone) (hw.of_le hone))).integrable_of_hasCompactSupport
      hψc.mul_right
  have hg2 : Integrable (fun y => u y * gradDens φ ψ w y) :=
    (hu.continuous.mul (continuous_gradDens h21 (hψ.of_le hone) (hw.of_le hone))).integrable_of_hasCompactSupport
      (hasCompactSupport_gradDens_left φ w hψc).mul_left
  refine ⟨?_, hg1, hg2, ?_⟩
  · simpa [IntegrableOn, Measure.restrict_univ] using h1
  · have hL : ∀ y, gradDens φ (fun y => ψ y * u y) w y = ψ y * gradDens φ u w y + u y * gradDens φ ψ w y :=
      fun y => (gradDensLeibniz_thm n φ ψ u w y (hψ.differentiable (by norm_num) y)
        (hu.differentiable (by norm_num) y)).1
    have h4' : ∫ y, ψ y * u y * maDens (Fin.cons w φ) y = -∫ y, gradDens φ (fun y => ψ y * u y) w y := by
      simpa [maInt, gradInt, Measure.restrict_univ] using h4
    rw [h4']
    simp_rw [hL]
    rw [integral_add hg1 hg2]
    ring
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
