-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.integral_processSquaredCost_processLawFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:48:18.327122+00:00
-- url     : https://prove2.me/submissions/4443b43f-6991-4a0c-b023-ccc6bb44cd59

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_a0.hex_68.Thm_FD1D_V5_ContinuousProcess_processLawFrom_eq_product
import Theorems.hex_62.hex_ea.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_noise_eq_actualConfigurationSquaredCost
import Theorems.hex_aa.hex_63.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_integrable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    (∫ z : ProcessState m,
        processSquaredCost L a (SupplyConfiguration.canonicalFallback hm) z
          ∂processLawFrom (L := L) μ₀ a fallback t) =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLawFrom (L := L) μ₀ a fallback t := by
  rw [processLawFrom_eq_product]
  have hprod :
      Integrable
        (processSquaredCost L a (SupplyConfiguration.canonicalFallback hm))
        ((spatialLawFrom (L := L) μ₀ a fallback t).prod noiseLaw) :=
    processSquaredCost_integrable L a
      (SupplyConfiguration.canonicalFallback hm) _
  rw [integral_prod _ hprod]
  apply integral_congr_ae
  filter_upwards with s
  exact
    integral_processSquaredCost_noise_eq_actualConfigurationSquaredCost
      L a hm s
end FD1D.V5.ContinuousProcess
