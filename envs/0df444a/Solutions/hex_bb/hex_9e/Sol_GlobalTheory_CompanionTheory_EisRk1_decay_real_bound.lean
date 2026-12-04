-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1.decay_real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:27:56.923247+00:00
-- url     : https://prove2.me/submissions/92f76ff9-bf78-4382-8a4e-2df7e4755e06

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
  GroundTheory.Automorphic.GodementSection IdeleGroup
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1
theorem _root_.solution {A B Z X₀ X₁ t κ : ℝ} {k n r : ℕ} (hA : 0 ≤ A) (hB : 0 < B) (hX₀ : 0 < X₀)
    (hX₁ : 0 < X₁) (ht : 0 < t) (hκ : 0 < κ) (h₀ : X₀ / B ≤ Z) (h₁ : X₁ / B ≤ Z)
    (h₂ : t * κ ≤ Z ^ n) :
    A * (Z ^ (k + k + n * r))⁻¹ ≤
      (t ^ r)⁻¹ * (A * B ^ (k + k) * (κ ^ r)⁻¹ * ((X₀ ^ k)⁻¹ * (X₁ ^ k)⁻¹)) := by
  have hY₀ : 0 < X₀ / B := div_pos hX₀ hB
  have hY₁ : 0 < X₁ / B := div_pos hX₁ hB
  have htκ : 0 < t * κ := mul_pos ht hκ
  have g₀ : (Z ^ k)⁻¹ ≤ ((X₀ / B) ^ k)⁻¹ := inv_anti₀ (pow_pos hY₀ k) (pow_le_pow_left₀ hY₀.le h₀ k)
  have g₁ : (Z ^ k)⁻¹ ≤ ((X₁ / B) ^ k)⁻¹ := inv_anti₀ (pow_pos hY₁ k) (pow_le_pow_left₀ hY₁.le h₁ k)
  have g₂ : ((Z ^ n) ^ r)⁻¹ ≤ ((t * κ) ^ r)⁻¹ :=
    inv_anti₀ (pow_pos htκ r) (pow_le_pow_left₀ htκ.le h₂ r)
  have hZ : 0 < Z := hY₀.trans_le h₀
  calc A * (Z ^ (k + k + n * r))⁻¹ = A * ((Z ^ k)⁻¹ * (Z ^ k)⁻¹ * ((Z ^ n) ^ r)⁻¹) := by
        rw [pow_add, pow_add, pow_mul, mul_inv, mul_inv]
    _ ≤ A * (((X₀ / B) ^ k)⁻¹ * ((X₁ / B) ^ k)⁻¹ * ((t * κ) ^ r)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        exact mul_le_mul (mul_le_mul g₀ g₁ (by positivity) (by positivity)) g₂ (by positivity)
          (by positivity)
    _ = (t ^ r)⁻¹ * (A * B ^ (k + k) * (κ ^ r)⁻¹ * ((X₀ ^ k)⁻¹ * (X₁ ^ k)⁻¹)) := by
        rw [div_pow, div_pow, inv_div, inv_div, mul_pow, mul_inv, pow_add]
        field_simp
end GlobalTheory.CompanionTheory.EisRk1
