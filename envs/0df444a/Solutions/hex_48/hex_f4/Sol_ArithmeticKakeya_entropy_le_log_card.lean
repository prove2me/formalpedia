-- Prove2me | solution 1 for ArithmeticKakeya.entropy_le_log_card
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T18:05:46.146365+00:00
-- url     : https://prove2.me/submissions/9840d35a-767e-4a2d-a53d-3e48d93b3332

import Mathlib
import Definitions.hex_df.hex_2b.Def_ArithmeticKakeya_Defs

open scoped BigOperators Classical
open Finset

private theorem p2m_fiber_mass {n : ℕ} (weight output : Fin n → ℝ)
    (hsum : ∑ i, weight i = 1) :
    ∑ z ∈ univ.image output, (∑ i ∈ univ.filter (fun i => output i = z), weight i) = 1 := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem output hi), hsum]

theorem solution {n : ℕ} (weight output : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) :
    ArithmeticKakeya.entropy weight output ≤ Real.log ((Finset.univ.image output).card : ℝ) := by
  classical
  let s := (univ : Finset (Fin n)).image output
  let p := fun z => ∑ i ∈ univ.filter (fun i => output i = z), weight i
  let k : ℝ := s.card
  have h0 : ∀ z, 0 ≤ p z := fun z => sum_nonneg (fun i _ => hw i)
  have h1 : ∑ z ∈ s, p z = 1 := p2m_fiber_mass weight output hsum
  have hs : s.Nonempty := by
    by_contra! he
    rw [he, sum_empty] at h1
    norm_num at h1
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Finset.card_pos.mpr hs
  change -(∑ z ∈ s, p z * Real.log (p z)) ≤ Real.log k
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ z ∈ s, (p z * Real.log k - p z + k⁻¹) := by
      apply sum_le_sum
      intro z hz
      rcases eq_or_lt_of_le (h0 z) with hz0 | hzpos
      · simp [← hz0, inv_nonneg.mpr hk.le]
      · have ht := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hk) hzpos)
        rw [Real.log_div (inv_ne_zero hk.ne') hzpos.ne', Real.log_inv] at ht
        have ht' := mul_le_mul_of_nonneg_left ht hzpos.le
        rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hzpos.ne'] at ht'
        linarith
    _ = Real.log k := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, one_mul, sum_const, nsmul_eq_mul]
      change Real.log k - 1 + k * k⁻¹ = Real.log k
      rw [mul_inv_cancel₀ hk.ne']
      ring

