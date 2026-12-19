-- Prove2me | solution 1 for ChoresWMMS.scale_profile_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:29:23.182071+00:00
-- url     : https://prove2.me/submissions/d1e67ee7-f5c7-4aa4-bbfa-4abe83a352ad

import Theorems.hex_4f.hex_4e.Thm_ChoresWMMS_per_chore_tail_identities

open Finset MeasureTheory

theorem solution {H : Type} [Fintype H] (p : H → ℝ) (a ρ s : ℝ) (ha : 0 ≤ a)
    (hρ : 0 < ρ) (hs : 0 < s) :
    (∑ h, max (p h - s * a) 0) - (∑ h, max (p h - ρ * a) 0) =
      -∫ q in ρ..s, (q * a * ((univ.filter (fun h => q * a < p h)).card : ℝ)) / q := by
  -- the integrand equals a * D(q a) on the integration interval
  have hcongr : (∫ q in ρ..s, (q * a * ((univ.filter (fun h => q * a < p h)).card : ℝ)) / q) =
      ∫ q in ρ..s, ∑ h, a * (if a * q < p h then (1 : ℝ) else 0) := by
    apply intervalIntegral.integral_congr
    intro q hq
    have hq0 : 0 < q := by
      rcases Set.mem_uIcc.mp hq with h | h <;> linarith [h.1]
    simp only
    rw [← mul_sum, sum_boole, mul_comm q a]
    field_simp
  rw [hcongr]
  have hint : ∀ h ∈ (univ : Finset H),
      IntervalIntegrable (fun q => a * (if a * q < p h then (1 : ℝ) else 0)) volume ρ s := by
    intro h _
    apply IntervalIntegrable.const_mul
    apply Antitone.intervalIntegrable
    intro x y hxy
    by_cases hy : a * y < p h
    · have : a * x < p h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxy ha) hy
      simp [hy, this]
    · simp only [hy, if_false]; split_ifs <;> norm_num
  rw [intervalIntegral.integral_finsetSum hint]
  have hper : ∀ h, (∫ q in ρ..s, a * (if a * q < p h then (1 : ℝ) else 0)) =
      max (p h - ρ * a) 0 - max (p h - s * a) 0 := by
    intro h
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · subst ha0; simp
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun z => if z < p h then (1 : ℝ) else 0)
          hapos.ne']
      rw [((ChoresWMMS.per_chore_tail_identities (p h)).1 (a * ρ) (a * s))]
      simp only [smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul, mul_comm a ρ, mul_comm a s]
  simp_rw [hper]
  rw [sum_sub_distrib]
  ring
