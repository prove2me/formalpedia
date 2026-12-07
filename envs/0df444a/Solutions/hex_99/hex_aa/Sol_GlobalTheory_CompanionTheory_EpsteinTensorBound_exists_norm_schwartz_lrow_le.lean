-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_norm_schwartz_lrow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:15.766697+00:00
-- url     : https://prove2.me/submissions/37bc89c1-3a92-4d6d-ac60-1b58882f3d95

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_c4.hex_84.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_norm_le_two_mul_infPart
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup
namespace GlobalTheory.CompanionTheory.EpsteinTensorBound
theorem _root_.solution (φ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Jd) (κ : G2), κ ∈ (maxCompact : Subgroup G2) →
      ‖φ (Adele2.infPart (lrow z κ))‖ ≤ C * ∏ w : InfinitePlace ℚ,
        ((1 + ‖((toInfinite ℚ z : (InfiniteAdeleRing ℚ)ˣ) : InfiniteAdeleRing ℚ) w‖) ^ k)⁻¹ := by
  set S := 2 ^ k * ((Finset.Iic (k, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨2 ^ k * S, by positivity, fun z κ hκ ↦ ?_⟩
  set y := Adele2.infPart (lrow z κ)
  set a := ‖((toInfinite ℚ z : (InfiniteAdeleRing ℚ)ˣ) : InfiniteAdeleRing ℚ) default‖ with ha
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl φ y
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 : a ≤ 2 * ‖y‖ := norm_le_two_mul_infPart z hκ
  have ha0 : 0 ≤ a := norm_nonneg _
  have h3 : (1 + a) ^ k ≤ 2 ^ k * (1 + ‖y‖) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  rw [Fintype.prod_unique, ← div_eq_mul_inv]
  have hpos : 0 < (1 + a) ^ k := by positivity
  change ‖φ y‖ ≤ 2 ^ k * S / (1 + a) ^ k
  rw [le_div_iff₀ hpos]
  calc ‖φ y‖ * (1 + a) ^ k ≤ ‖φ y‖ * (2 ^ k * (1 + ‖y‖) ^ k) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = 2 ^ k * ((1 + ‖y‖) ^ k * ‖φ y‖) := by ring
    _ ≤ 2 ^ k * S := mul_le_mul_of_nonneg_left h1 (by positivity)
end GlobalTheory.CompanionTheory.EpsteinTensorBound
