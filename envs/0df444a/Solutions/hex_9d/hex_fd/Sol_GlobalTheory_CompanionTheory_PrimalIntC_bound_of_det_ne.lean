-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.bound_of_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:42.18499+00:00
-- url     : https://prove2.me/submissions/e6473fd3-6c6f-48f2-94ec-37f038f17214

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_CompanionTheory_PrimalIntC_height_power
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution (N : ℕ) (C K σ J p pN E A c2 c1 nh : ℝ) (hA : 0 < A) (hc : 0 < c2)
    (hnh : 0 ≤ nh) (hc1 : 1 ≤ c1) (hE : 0 ≤ E) (hK : 0 ≤ K) (hp : 0 ≤ p) (hpN : p ≤ pN)
    (hJ : J ≤ C * p * (A ^ 2 / c2 ^ 2) ^ (1 / 2 - σ))
    (hI : pN ≤ K * (A ^ 2)⁻¹ / ((1 + nh) ^ N * (1 + E) ^ N))
    (hcE : c1 ≤ 2 * (1 + E)) :
    A⁻¹ * J ≤ (|C| * K * 2 ^ N) *
      (A ^ (-2 - 2 * σ) * c2 ^ (2 * σ - 1) / ((1 + nh) ^ N * c1 ^ N)) := by
  rw [height_power A c2 σ hA hc] at hJ
  have hQ : 0 ≤ A ^ (1 - 2 * σ) * c2 ^ (2 * σ - 1) :=
    mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hc.le _)
  have hAs : A ^ (-2 - 2 * σ) = A⁻¹ * (A ^ 2)⁻¹ * A ^ (1 - 2 * σ) := by
    have e : (-2 - 2 * σ) = -(1 : ℝ) + -(2 : ℝ) + (1 - 2 * σ) := by ring
    rw [e, Real.rpow_add hA, Real.rpow_add hA, Real.rpow_neg hA.le, Real.rpow_neg hA.le,
      Real.rpow_one]
    norm_num
  have hden : 1 / (1 + E) ^ N ≤ 2 ^ N / c1 ^ N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hcE N
  have hI2 : pN ≤ K * (A ^ 2)⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N) := by
    refine hI.trans ?_
    have hn : 0 ≤ K * (A ^ 2)⁻¹ / (1 + nh) ^ N := by positivity
    calc K * (A ^ 2)⁻¹ / ((1 + nh) ^ N * (1 + E) ^ N)
        = K * (A ^ 2)⁻¹ / (1 + nh) ^ N * (1 / (1 + E) ^ N) := by
          rw [div_mul_div_comm, mul_one]
      _ ≤ K * (A ^ 2)⁻¹ / (1 + nh) ^ N * (2 ^ N / c1 ^ N) := mul_le_mul_of_nonneg_left hden hn
      _ = K * (A ^ 2)⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N) := by rw [div_mul_div_comm]
  have hAi : 0 ≤ A⁻¹ := by positivity
  have hJ2 : J ≤ |C| * (K * (A ^ 2)⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N)) *
      (A ^ (1 - 2 * σ) * c2 ^ (2 * σ - 1)) := by
    refine hJ.trans (mul_le_mul_of_nonneg_right ?_ hQ)
    calc C * p ≤ |C| * p := mul_le_mul_of_nonneg_right (le_abs_self C) hp
      _ ≤ |C| * pN := mul_le_mul_of_nonneg_left hpN (abs_nonneg C)
      _ ≤ _ := mul_le_mul_of_nonneg_left hI2 (abs_nonneg C)
  calc A⁻¹ * J ≤ A⁻¹ * (|C| * (K * (A ^ 2)⁻¹ * 2 ^ N / ((1 + nh) ^ N * c1 ^ N)) *
        (A ^ (1 - 2 * σ) * c2 ^ (2 * σ - 1))) := mul_le_mul_of_nonneg_left hJ2 hAi
    _ = _ := by
      rw [hAs]
      ring
end GlobalTheory.CompanionTheory.PrimalIntC
