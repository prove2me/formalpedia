-- Prove2me | solution 1 for GlobalTheory.PMon.Gauss.ratio_proportional_target
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:20:55.115542+00:00
-- url     : https://prove2.me/submissions/8e5655ef-d04f-4195-b11b-8834cdecb552

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvexStatement
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationSubEqIntMulRadiusStatement
import Definitions.hex_f4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisSubUnitLeDigitStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioProportionalTarget
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_PMon_Gauss_RatioProp_eq_zc_mul
import Theorems.hex_d3.hex_7f.Thm_GlobalTheory_PMon_Gauss_RatioProp_gC_eq_of_vr
import Theorems.hex_4a.hex_fa.Thm_GlobalTheory_PMon_Gauss_RatioProp_gC_lpow
import Theorems.hex_a1.hex_41.Thm_GlobalTheory_PMon_Gauss_RatioProp_iter_lpow
import Theorems.hex_88.hex_88.Thm_GlobalTheory_PMon_Gauss_RatioProp_lpow_ne_zero
import Theorems.hex_03.hex_8a.Thm_GlobalTheory_PMon_Gauss_RatioProp_rho_pos
import Theorems.hex_53.hex_f3.Thm_GlobalTheory_T_acrisValuation_sub_eq_int_mul_radius
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
open RatioProp
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (h s : ℕ), s < h → ∀ w w' : Formalism.Per.Acris l,
    (φc l)^[h] w = (l : Formalism.Per.Acris l) ^ s * w → (φc l)^[h] w' = (l : Formalism.Per.Acris l) ^ s * w' → w' ≠ 0 →
    φc l w * w' = w * φc l w' → ∃ c d : ℤ_[l], c ≠ 0 ∧ zc l c * w = zc l d * w' := by
  intro l _ h s hs w w' _ he' hw' hr
  by_cases hw : w = 0
  · exact ⟨1, 0, one_ne_zero, by rw [hw, mul_zero, map_zero, zero_mul]⟩
  obtain ⟨n, hn⟩ := GlobalTheory.T.acrisValuation_sub_eq_int_mul_radius l h s hs w w' he' hw hw' hr
  have hg : ∀ ρ : ℝ, (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → gC l ρ w = ρ ^ n * gC l ρ w' :=
    fun ρ h0 h1 => gC_eq_of_vr hw hw' n hn h0 h1
  rcases le_or_gt 0 n with hn0 | hn0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn0).symm⟩
    obtain ⟨c, hc⟩ := eq_zc_mul hs (W := w) (W' := (l : Formalism.Per.Acris l) ^ m * w')
      (by rw [iter_lpow, he']; ring) (lpow_ne_zero hw' m)
      (by rw [map_mul, map_pow, map_natCast]; linear_combination (l : Formalism.Per.Acris l) ^ m * hr)
      (fun ρ h0 h1 => by rw [hg ρ h0 h1, gC_lpow h0 h1, zpow_natCast])
    refine ⟨1, c * (l : ℤ_[l]) ^ m, one_ne_zero, ?_⟩
    rw [map_one, one_mul, hc, map_mul, map_pow, map_natCast]
    ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -n := ⟨(-n).toNat, Int.toNat_of_nonneg (by omega)⟩
    obtain ⟨c, hc⟩ := eq_zc_mul hs (W := (l : Formalism.Per.Acris l) ^ m * w) (W' := w') he' hw'
      (by rw [map_mul, map_pow, map_natCast]; linear_combination (l : Formalism.Per.Acris l) ^ m * hr)
      (fun ρ h0 h1 => by
        rw [gC_lpow h0 h1, hg ρ h0 h1, ← mul_assoc, ← zpow_natCast, hm,
          ← zpow_add₀ (ne_of_gt (rho_pos h0)), neg_add_cancel, zpow_zero, one_mul])
    refine ⟨(l : ℤ_[l]) ^ m, c, pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero), ?_⟩
    rw [map_pow, map_natCast, hc]
