-- Prove2me | solution 1 for OAI.Cotype.geometric_level_card_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:06:52.019912+00:00
-- url     : https://prove2.me/submissions/e0a8ba62-5992-4f13-af8e-34e5b770ba12

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality

open OAI OAI.Cotype
open scoped BigOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]


omit [NormedSpace ℝ X] in
theorem solution {N n k : ℕ} (hn : 0 < n) {p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hrp : r^p = n)
    (x : Fin N → X) (hx : (∑ i, ‖x i‖^p) ≤ 1)
    (s : Finset (Fin N)) (hs : ∀ i ∈ s, (r⁻¹)^(k+1) ≤ ‖x i‖) :
    s.card ≤ n^(k+1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : ∀ i ∈ s, ((n : ℝ) ^ (k + 1))⁻¹ ≤ ‖x i‖ ^ p := by
    intro i hi
    have h1 : ((r⁻¹) ^ (k + 1)) ^ p ≤ ‖x i‖ ^ p :=
      Real.rpow_le_rpow (by positivity) (hs i hi) hp.le
    calc ((n : ℝ) ^ (k + 1))⁻¹ = ((r⁻¹) ^ (k + 1)) ^ p := by
          rw [← hrp, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast r,
            ← Real.rpow_natCast (r ^ p), ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, mul_comm]
      _ ≤ _ := h1
  have hsum : (s.card : ℝ) * ((n : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
    calc (s.card : ℝ) * ((n : ℝ) ^ (k + 1))⁻¹ = ∑ _i ∈ s, ((n : ℝ) ^ (k + 1))⁻¹ := by simp
      _ ≤ ∑ i ∈ s, ‖x i‖ ^ p := Finset.sum_le_sum hb
      _ ≤ ∑ i, ‖x i‖ ^ p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by positivity)
      _ ≤ 1 := hx
  have hpos : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  rw [← div_eq_mul_inv, div_le_one hpos] at hsum
  exact_mod_cast hsum

