-- Prove2me | solution 1 for MeanVarASD.AFSD.normalization
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:04:10.911646+00:00
-- url     : https://prove2.me/submissions/fcbf46f6-f465-4c0a-8584-f2a730832e4e

import Mathlib
import Definitions.hex_d9.hex_63.Def_MeanVarASD_AFSD_Defs

open MeanVarASD.AFSD

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (v : ℝ → ℝ) (hv : v ∈ UClass γ γ)
    (δ : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ ∃ u : ℝ → ℝ, Differentiable ℝ u ∧ u δ = 0 ∧
      (∀ x, γ ≤ deriv u x ∧ deriv u x ≤ 1) ∧ ∀ x, v x = a * u x + b := by
  obtain ⟨hC, hR⟩ := hv
  have hd : Differentiable ℝ v := hC.differentiable (by norm_num)
  have hcmp : ∀ x y, γ * deriv v y ≤ deriv v x := by
    intro x y
    rcases le_total x y with h | h
    · exact (hR x y h).2.1
    · exact (hR y x h).2.2.2
  have hnn : ∀ x, 0 ≤ deriv v x := fun x => by
    have := (hR x x le_rfl).1
    exact (mul_nonneg_iff_of_pos_left hγ0).mp this
  have hbdd : BddAbove (Set.range (deriv v)) := ⟨deriv v 0 / γ, by
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ hγ0]; linarith [hcmp 0 x]⟩
  set M := ⨆ x, deriv v x with hM
  have hle : ∀ x, deriv v x ≤ M := fun x => le_ciSup hbdd x
  have hge : ∀ x, γ * M ≤ deriv v x := fun x => by
    rw [← le_div_iff₀' hγ0]
    exact ciSup_le fun y => by rw [le_div_iff₀' hγ0]; exact hcmp x y
  rcases (hnn 0).trans (hle 0) |>.eq_or_lt with h0 | hpos
  · refine ⟨0, v δ, le_rfl, fun x => x - δ, by fun_prop, by simp, fun x => ?_, fun x => ?_⟩
    · rw [deriv_sub_const, deriv_id'']; exact ⟨hγ1, le_rfl⟩
    · have hz : ∀ x, deriv v x = 0 := fun x => le_antisymm (h0 ▸ hle x) (hnn x)
      simp only [zero_mul, zero_add]
      exact is_const_of_deriv_eq_zero hd hz x δ
  · refine ⟨M, v δ, hpos.le, fun x => (v x - v δ) / M, by fun_prop, by simp, fun x => ?_,
      fun x => ?_⟩
    · have : deriv (fun x => (v x - v δ) / M) x = deriv v x / M := by
        rw [deriv_div_const, deriv_sub_const]
      rw [this, le_div_iff₀ hpos, div_le_one hpos]
      exact ⟨hge x, hle x⟩
    · field_simp; ring
