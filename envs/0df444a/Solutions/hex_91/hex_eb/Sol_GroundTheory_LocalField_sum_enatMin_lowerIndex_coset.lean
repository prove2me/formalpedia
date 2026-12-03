-- Prove2me | solution 1 for GroundTheory.LocalField.sum_enatMin_lowerIndex_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:06.982358+00:00
-- url     : https://prove2.me/submissions/5c32e5a9-d5c2-4202-bdfd-8fd2acaefd7d

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Theorems.hex_f6.hex_bc.Thm_GroundTheory_LocalField_enatMin_min
import Theorems.hex_15.hex_23.Thm_GroundTheory_LocalField_sum_filter_restrictNormalHom_eq
import Theorems.hex_34.hex_1b.Thm_GroundTheory_LocalField_exists_lowerIndex_eq_herbrandPhi
import Theorems.hex_ab.hex_87.Thm_GroundTheory_LocalField_card_lowerRamificationGroup_zero
import Theorems.hex_ef.hex_f3.Thm_GroundTheory_LocalField_herbrandPhi_eq_sum_lowerIndex
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.lowerIndex_one



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (σ : L ≃ₐ[K] L) {u : ℝ} (hu : -1 ≤ u) :
    ∑ τ : L ≃ₐ[M] L, enatMin (lowerIndex K L (σ * τ.restrictScalars K)) (u + 1) =
      ramificationIndex M L *
        enatMin (lowerIndex K M (AlgEquiv.restrictNormalHom M σ)) (herbrandPhi M L u + 1) := by
  classical
  obtain ⟨σ₀, hres, -, hmin, h1, hne⟩ := exists_lowerIndex_eq_herbrandPhi M σ
  have hre : ∑ τ : L ≃ₐ[M] L, enatMin (lowerIndex K L (σ * τ.restrictScalars K)) (u + 1) =
      ∑ τ : L ≃ₐ[M] L, enatMin (lowerIndex K L (σ₀ * τ.restrictScalars K)) (u + 1) := by
    rw [← sum_filter_restrictNormalHom_eq M (fun ρ ↦ enatMin (lowerIndex K L ρ) (u + 1)) σ,
      ← sum_filter_restrictNormalHom_eq M (fun ρ ↦ enatMin (lowerIndex K L ρ) (u + 1)) σ₀, hres]
  rw [hre]
  simp_rw [hmin, enatMin_min]
  have he : (0 : ℝ) < ramificationIndex M L := by exact_mod_cast ramificationIndex_pos M L
  have hH : ∀ w : ℝ, 0 ≤ w → ∑ τ : L ≃ₐ[M] L, enatMin (lowerIndex M L τ) w =
      ramificationIndex M L * (herbrandPhi M L (w - 1) + 1) := by
    intro w hw
    rw [herbrandPhi_eq_sum_lowerIndex (K := M) (L := L) (by linarith), sub_add_cancel,
      card_lowerRamificationGroup_zero M L, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ he.ne',
      one_mul]
  by_cases hs : AlgEquiv.restrictNormalHom M σ = 1
  · rw [h1 hs, enatMin_top, hs, lowerIndex_one, enatMin_top, hH (u + 1) (by linarith),
      add_sub_cancel_right]
  · obtain ⟨m, k, hm, hk, hkφ⟩ := hne hs
    rw [hm, hk, enatMin_coe, enatMin_coe, hH _ (le_min (Nat.cast_nonneg m) (by linarith))]
    have hinner : herbrandPhi M L (min (m : ℝ) (u + 1) - 1) + 1 =
        min (k : ℝ) (herbrandPhi M L u + 1) := by
      rw [← min_sub_sub_right, add_sub_cancel_right,
        (herbrandPhi_strictMono (K := M) (L := L)).monotone.map_min, hkφ, min_add_add_right]
    rw [hinner]
end GroundTheory.LocalField
