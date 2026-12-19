-- Prove2me | solution 1 for ChoresWMMS.explicit_parameters_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:31:09.032593+00:00
-- url     : https://prove2.me/submissions/18dd7bd4-2869-44aa-9584-fad4c150bfed

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

namespace EXP

theorem logρ0 : (194979241/2000000000 : ℝ) ≤ Real.log (689/625 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (64/689 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (64/689 : ℝ)) = - Real.log (689/625 : ℝ) := by
    rw [show (1 : ℝ) - (64/689 : ℝ) = ((689/625 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  linarith [h2.1, h2.2]

theorem logg0 : Real.log (15109/5512 : ℝ) ≤ (2520907649/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (4085/15109 : ℝ)) (by norm_num [abs_of_pos]) 16
  have h1 : Real.log (1 - (4085/15109 : ℝ)) = - Real.log (15109/11024 : ℝ) := by
    rw [show (1 : ℝ) - (4085/15109 : ℝ) = ((15109/11024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have u2 := Real.log_two_lt_d9
  have e : Real.log (15109/5512 : ℝ) = Real.log 2 + Real.log (15109/11024 : ℝ) := by
    rw [show (15109/5512 : ℝ) = (2:ℝ) * (15109/11024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]; linarith [h2.1, h2.2]

theorem wmms_nonneg {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  unfold WMMS
  apply mul_nonneg (le_of_lt (hI.1 i))
  apply Finset.le_inf'
  intro A _
  unfold unfairness
  obtain ⟨j⟩ := (inferInstance : Nonempty N)
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ j))
  apply div_nonneg _ (le_of_lt (hI.1 j))
  unfold Instance.cost
  exact Finset.sum_nonneg fun e _ => hI.2 i e

end EXP

open EXP

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M] :
    (1 + Real.log ((15109 / 5000 : ℝ) / (689 / 625))) /
        ((1 + Real.log (689 / 625 : ℝ)) / (689 / 625) - 1 / (15109 / 5000)) < 604367 / 200000 ∧
    ((604367 / 200000 : ℝ) + 689 / 625) * (1 + 1 / 10 ^ 6) = 824847824847 / 200000000000 ∧
    (824847824847 / 200000000000 : ℝ) < 4.12424 ∧
    ∀ (I : Instance N M) (μ : N → ℝ) (A : M → N), I.Valid →
      (∀ i, WMMS I i ≤ μ i ∧ μ i ≤ (1 + 1 / 10 ^ 6) * WMMS I i) → (∀ i, 0 < μ i) →
      (∀ i, ∑ h ∈ bundle A i, I.w i * I.v i h / μ i ≤ (604367 / 200000 + 689 / 625) * I.w i) →
      IsApproxWMMS I 4.12424 A := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · have hL := logρ0
    have hU := logg0
    rw [show (15109 / 5000 : ℝ) / (689 / 625) = 15109 / 5512 by norm_num]
    have hden0 : (0 : ℝ) < (1 + (194979241/2000000000 : ℝ)) / (689 / 625) - 1 / (15109 / 5000) := by
      norm_num
    have hden : (1 + (194979241/2000000000 : ℝ)) / (689 / 625) - 1 / (15109 / 5000) ≤
        (1 + Real.log (689 / 625 : ℝ)) / (689 / 625) - 1 / (15109 / 5000) := by
      have := div_le_div_of_nonneg_right (show 1 + (194979241/2000000000 : ℝ) ≤ 1 + Real.log (689/625) by linarith)
        (show (0:ℝ) ≤ 689 / 625 by norm_num)
      linarith
    have hnum : 0 ≤ 1 + Real.log (15109 / 5512 : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 15109 / 5512 by norm_num); linarith
    calc (1 + Real.log (15109 / 5512 : ℝ)) /
          ((1 + Real.log (689 / 625 : ℝ)) / (689 / 625) - 1 / (15109 / 5000))
        ≤ (1 + (2520907649/2500000000 : ℝ)) /
          ((1 + (194979241/2000000000 : ℝ)) / (689 / 625) - 1 / (15109 / 5000)) :=
          div_le_div₀ (by norm_num) (by linarith) hden0 hden
      _ < 604367 / 200000 := by norm_num
  · intro I μ A hI hμ hμ0 hA i
    have hw := hI.1 i
    have hW := wmms_nonneg I hI i
    have h1 : I.cost i (bundle A i) = μ i / I.w i * ∑ h ∈ bundle A i, I.w i * I.v i h / μ i := by
      unfold Instance.cost; rw [mul_sum]; apply sum_congr rfl; intro h _
      field_simp [ne_of_gt hw, ne_of_gt (hμ0 i)]
    have h3 : 0 ≤ μ i / I.w i := div_nonneg (le_of_lt (hμ0 i)) (le_of_lt hw)
    have h4 : I.cost i (bundle A i) ≤ (604367 / 200000 + 689 / 625) * μ i := by
      rw [h1]
      calc μ i / I.w i * ∑ h ∈ bundle A i, I.w i * I.v i h / μ i
          ≤ μ i / I.w i * ((604367 / 200000 + 689 / 625) * I.w i) :=
            mul_le_mul_of_nonneg_left (hA i) h3
        _ = (604367 / 200000 + 689 / 625) * μ i := by field_simp [ne_of_gt hw]
    have h5 := (hμ i).2
    show I.cost i (bundle A i) ≤ 4.12424 * WMMS I i
    nlinarith
