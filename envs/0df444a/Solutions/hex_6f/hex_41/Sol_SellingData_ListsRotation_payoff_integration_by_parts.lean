-- Prove2me | solution 1 for SellingData.ListsRotation.payoff_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:44.636863+00:00
-- url     : https://prove2.me/submissions/b47c3109-aa1b-4fec-8f8e-1a1adc415d7c

import Mathlib
import Definitions.hex_70.hex_15.Def_SellingData_ListsRotation_Setting

open SellingData.ListsRotation

theorem solution (M : Model) :
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ c ∈ Set.Icc M.vLo M.vHi,
      M.payoff α c = ∫ v in c..M.vHi, (1 - M.H v α) := by
  intro α hα c hc
  have hsub : Set.uIcc c M.vHi ⊆ Set.Icc M.vLo M.vHi := by
    rw [Set.uIcc_of_le hc.2]
    exact fun _ hv => ⟨hc.1.trans hv.1, hv.2⟩
  have hH := (M.H_cont α hα).mono hsub
  have hd : ∀ v ∈ Set.Ioo (min c M.vHi) (max c M.vHi),
      HasDerivAt (fun x => M.H x α) (M.h v α) v := by
    rw [min_eq_left hc.2, max_eq_right hc.2]
    exact fun v hv => M.H_hasDerivAt α hα v ⟨hc.1.trans_lt hv.1, hv.2⟩
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun v => v - c) (u' := fun _ => 1) (v' := fun v => M.h v α)
    (continuous_id.sub continuous_const).continuousOn hH
    (fun v _ => (hasDerivAt_id' v).sub_const c) hd
    intervalIntegrable_const ((M.h_cont α hα).mono hsub).intervalIntegrable
  rw [Model.payoff, intervalIntegral.integral_sub intervalIntegrable_const hH.intervalIntegrable,
    intervalIntegral.integral_const]
  simpa only [M.H_vHi α hα, sub_self, zero_mul, sub_zero, one_mul, smul_eq_mul, mul_one] using parts
