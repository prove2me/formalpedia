-- Prove2me | solution 1 for GlobalTheory.Sieg.Gal.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:22.995667+00:00
-- url     : https://prove2.me/submissions/4f57cafb-c29b-49ae-9934-5800fbc0b929

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_77.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasQExpansionModularForm
import Definitions.hex_28.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitCoeffGaloisLevel
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_11.hex_6f.Thm_GlobalTheory_HasQExpansion_exists_analytic
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model GlobalTheory.Sieg.Hol PowerSeries
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Gal
local notation "𝕢" => Function.Periodic.qParam
variable {σ : ℂ ≃+* ℂ} {h : ℝ} {f f' g g' : ℍ → ℂ}
namespace GlobalTheory.Sieg.Gal
theorem _root_.solution (hh : 0 < h) {φ : PowerSeries ℂ} (hf : HasQExpansion h f φ) (h0 : coeff 0 φ ≠ 0)
    (hz : ∀ τ, f τ ≠ 0) : ∃ ψ, HasQExpansion h (fun τ => (f τ)⁻¹) ψ ∧ φ * ψ = 1 := by
  obtain ⟨F, hF, hF0, hfF⟩ := hf.exists_analytic hh
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0 := by
    intro z hz1
    rcases eq_or_ne z 0 with rfl | hz0
    · rwa [hF0]
    · have hq : ‖z‖ < 1 := by simpa using hz1
      have h1 := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hq hz0
      have := hz ⟨_, h1⟩
      rw [hfF] at this
      simpa only [Function.Periodic.qParam_right_inv hh.ne' hz0] using this
  have hd : DifferentiableOn ℂ (fun z => (F z)⁻¹) (Metric.ball 0 1) := hF.differentiableOn.inv hne
  have key : HasQExpansion h (fun τ => (f τ)⁻¹)
      (PowerSeries.mk fun n => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun z => (F z)⁻¹) 0) := by
    intro τ
    have := Complex.hasSum_taylorSeries_on_ball hd (z := 𝕢 h τ)
      (by simpa using Function.Periodic.norm_qParam_lt_one hh τ.im_pos)
    simp only [hfF]
    convert! this using 1
    funext n
    simp only [coeff_mk, sub_zero, smul_eq_mul]; ring
  refine ⟨_, key, ?_⟩
  refine HasQExpansion.unique hh (hf.mul key) ?_
  have := HasQExpansion.const h 1
  rw [map_one] at this
  exact this.congr fun τ => mul_inv_cancel₀ (hz τ)
end GlobalTheory.Sieg.Gal
