-- Prove2me | solution 1 for HardCoreLocalSampling.Local.uniform_root_margin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:34:12.769055+00:00
-- url     : https://prove2.me/submissions/6a4dc4dd-36cb-4784-9d3e-d00ba1751428

import Mathlib
import Definitions.hex_fa.hex_97.Def_HardCoreLocalSampling_Local_Params
namespace HardCoreLocalSampling.Local

theorem L12_sech_bounds (L x : ℝ) (hL : 0 < L) (hx0 : 0 ≤ x) (hxU : x ≤ Real.arsinh (Real.sqrt L)) :
    1 / (1 + L) ≤ ((Real.cosh x)⁻¹) ^ 2 ∧ ((Real.cosh x)⁻¹) ^ 2 ≤ 1 := by
  have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hcpos : 0 < Real.cosh x := Real.cosh_pos x
  have hU : Real.cosh x ≤ Real.cosh (Real.arsinh (Real.sqrt L)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hx0, abs_of_nonneg (le_trans hx0 hxU)]
    exact hxU
  have hcU2 : Real.cosh (Real.arsinh (Real.sqrt L)) ^ 2 = 1 + L := by
    rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity), Real.sq_sqrt hL.le]
  have hsq : Real.cosh x ^ 2 ≤ 1 + L := by
    rw [← hcU2]; exact pow_le_pow_left₀ hcpos.le hU 2
  have h1sq : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  rw [inv_pow]
  constructor
  · rw [div_le_iff₀ (by linarith), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact inv_le_one_of_one_le₀ h1sq

end HardCoreLocalSampling.Local

open HardCoreLocalSampling.Local

theorem solution (Delta : ℕ) (lam : ℚ) (hS : Standing Delta lam) (d : ℕ)
    (hd : d ≤ Delta) (c : Fin d → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hcU : ∀ i, c i ≤ Umsg (lam : ℝ)) :
    (mParam Delta lam : ℝ) ≤ Pd (lam : ℝ) c ∧ Pd (lam : ℝ) c ≤ 1 - (mParam Delta lam : ℝ) := by
  obtain ⟨-, hlam, -⟩ := hS
  set L : ℝ := (lam : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast hlam
  have hb : ∀ i, 1 / (1 + L) ≤ ((Real.cosh (c i))⁻¹) ^ 2 ∧ ((Real.cosh (c i))⁻¹) ^ 2 ≤ 1 :=
    fun i => L12_sech_bounds L (c i) hL (hc0 i) (hcU i)
  set Q : ℝ := ∏ i, ((Real.cosh (c i))⁻¹) ^ 2 with hQ
  have hQ1 : Q ≤ 1 := Finset.prod_le_one (fun i _ => by positivity) (fun i _ => (hb i).2)
  have hQlo : (1 / (1 + L)) ^ d ≤ Q := by
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin d => 1 / (1 + L))
      (g := fun i => ((Real.cosh (c i))⁻¹) ^ 2) (fun i _ => by positivity) (fun i _ => (hb i).1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQlo
  have hPd : Pd L c = 1 / (1 + L * Q) := rfl
  have hm1 : (mParam Delta lam : ℝ) ≤ 1 / (1 + L) := by
    have : mParam Delta lam ≤ 1 / (1 + lam) := le_trans (min_le_left _ _) (min_le_left _ _)
    have := (Rat.cast_le (K := ℝ)).mpr this
    simpa [hLdef] using this
  have hm2 : (mParam Delta lam : ℝ) ≤ L / ((1 + L) ^ Delta + L) := by
    have : mParam Delta lam ≤ lam / ((1 + lam) ^ Delta + lam) :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have := (Rat.cast_le (K := ℝ)).mpr this
    simpa [hLdef] using this
  rw [hPd]
  constructor
  · refine le_trans hm1 ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · have hpowle : (1 + L) ^ d ≤ (1 + L) ^ Delta := pow_le_pow_right₀ (by linarith) hd
    have hQlo' : 1 / (1 + L) ^ Delta ≤ Q := by
      refine le_trans ?_ hQlo
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hpowle
    have hP : (0 : ℝ) < (1 + L) ^ Delta := by positivity
    have key : L / ((1 + L) ^ Delta + L) ≤ 1 - 1 / (1 + L * Q) := by
      have h1 : 1 - 1 / (1 + L * Q) = L * Q / (1 + L * Q) := by
        field_simp; ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have hLQ : L ≤ L * Q * (1 + L) ^ Delta := by
        have := mul_le_mul_of_nonneg_left hQlo' (le_of_lt hL)
        rw [mul_one_div, div_le_iff₀ hP] at this
        linarith
      nlinarith
    linarith
