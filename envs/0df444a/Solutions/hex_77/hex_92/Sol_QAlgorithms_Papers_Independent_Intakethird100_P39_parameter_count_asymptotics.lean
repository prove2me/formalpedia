-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P39.parameter_count_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:34:40.048555+00:00
-- url     : https://prove2.me/submissions/a023289c-c9ab-4121-957a-9c4295ef188a

import Definitions.hex_2f.hex_f8.Def_QAlgorithms_Papers_Independent_Intakethird100_P39

namespace QAlgorithms.Papers.Independent.Intakethird100.P39.PCA

open Filter Topology

lemma t_id_div : Tendsto (fun n : ℕ => (n : ℝ) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)

lemma t_one_div : Tendsto (fun n : ℕ => 1 / (4 : ℝ) ^ n) atTop (𝓝 0) := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  simpa [one_div_pow] using this

lemma t_q_div (m : ℕ) : Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (4 : ℝ) ^ n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t_id_div
    (fun n => by positivity) (fun n => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self n m)) (by positivity)

lemma t_demand (m : ℕ) :
    Tendsto (fun n : ℕ => marginalDemand n m / (4 : ℝ) ^ n) atTop (𝓝 1) := by
  have h : ∀ n : ℕ, marginalDemand n m / (4 : ℝ) ^ n =
      1 + (1 - 2 * (4 : ℝ) ^ (m - m / 2)) * (1 / (4 : ℝ) ^ n) -
        ((4 : ℝ) ^ m - 1) * (((n / m : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
    intro n
    have : (4 : ℝ) ^ n ≠ 0 := by positivity
    simp only [marginalDemand]
    field_simp
    ring
  simp_rw [h]
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := 1 - 2 * (4 : ℝ) ^ (m - m / 2))).mul t_one_div)).sub
    ((tendsto_const_nhds (x := (4 : ℝ) ^ m - 1)).mul (t_q_div m))
  simpa using this

lemma t_ceil (x w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hw0 : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => ((⌈x n⌉ : ℤ) - x n) * w n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw0
    (fun n => mul_nonneg (sub_nonneg.mpr (Int.le_ceil _)) (hw n)) (fun n => ?_)
  have h1 : ((⌈x n⌉ : ℤ) : ℝ) - x n ≤ 1 := by linarith [Int.ceil_lt_add_one (x n)]
  simpa using mul_le_mul_of_nonneg_right h1 (hw n)

lemma t_q_over_n (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (1 / m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow : Tendsto (fun n : ℕ => 1 / (m : ℝ) - 1 / n) atTop (𝓝 (1 / m)) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : n < m * (n / m + 1) := Nat.lt_mul_div_succ n (by omega)
    have hlt' : (n : ℝ) < m * (((n / m : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_add_div _ _ hn'.ne' hn'.ne', div_le_div_iff₀ hm' (by positivity)]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : n / m * m ≤ n := Nat.div_mul_le_self n m
    have hle' : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast hle
    rw [div_le_div_iff₀ hn' hm']
    linarith

lemma t_gate (m : ℕ) :
    Tendsto (fun n : ℕ => (marginalGateBound n m : ℝ) / (4 : ℝ) ^ n) atTop
      (𝓝 (1 / marginalIncrement m)) := by
  have h : ∀ n : ℕ, (marginalGateBound n m : ℝ) / (4 : ℝ) ^ n =
      ((⌈marginalDemand n m / marginalIncrement m⌉ : ℤ) - marginalDemand n m / (marginalIncrement m)) * (1 / (4 : ℝ) ^ n) +
        (marginalDemand n m / (4 : ℝ) ^ n) / marginalIncrement m + ((n / m : ℕ) : ℝ) / (4 : ℝ) ^ n := by
    intro n
    simp only [marginalGateBound, Int.cast_add, Int.cast_natCast]
    ring
  simp_rw [h]
  have := ((t_ceil (fun n => marginalDemand n m / (marginalIncrement m)) _ (fun n => by positivity) t_one_div).add
    ((t_demand m).div_const (marginalIncrement m))).add (t_q_div m)
  simpa using this

lemma t_slot (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => (marginalSlotBound n m : ℝ) * n / (4 : ℝ) ^ n) atTop
      (𝓝 (m / marginalIncrement m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h : ∀ n : ℕ, (marginalSlotBound n m : ℝ) * n / (4 : ℝ) ^ n =
      (n : ℝ) / (4 : ℝ) ^ n +
      ((⌈marginalDemand n m / (((n / m : ℕ) : ℝ) * (marginalIncrement m))⌉ : ℤ) -
          marginalDemand n m / (((n / m : ℕ) : ℝ) * (marginalIncrement m))) * ((n : ℝ) / (4 : ℝ) ^ n) +
        (marginalDemand n m / (4 : ℝ) ^ n) * ((((n / m : ℕ) : ℝ) / n)⁻¹) / marginalIncrement m := by
    intro n
    simp only [marginalSlotBound, Int.cast_add, Int.cast_one]
    rw [inv_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp_rw [h]
  have hinv : Tendsto (fun n : ℕ => (((n / m : ℕ) : ℝ) / n)⁻¹) atTop (𝓝 (1 / (m : ℝ))⁻¹) :=
    (t_q_over_n m hm).inv₀ (by simpa using hm')
  have := (t_id_div.add (t_ceil (fun n => marginalDemand n m / (((n / m : ℕ) : ℝ) * marginalIncrement m)) _ (fun n => by positivity) t_id_div)).add
    (((t_demand m).mul hinv).div_const (marginalIncrement m))
  convert this using 2
  simp

end QAlgorithms.Papers.Independent.Intakethird100.P39.PCA

open QAlgorithms.Papers.Independent.Intakethird100.P39 in
theorem solution :
    Filter.Tendsto (fun n : ℕ => (marginalGateBound n 2 : ℝ) / (4 : ℝ) ^ n)
      Filter.atTop (nhds (1 / 9 : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (marginalGateBound n 10 : ℝ) / (4 : ℝ) ^ n)
      Filter.atTop (nhds (1 / 1046529 : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (marginalSlotBound n 2 : ℝ) * n / (4 : ℝ) ^ n)
      Filter.atTop (nhds (2 / 9 : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (marginalSlotBound n 10 : ℝ) * n / (4 : ℝ) ^ n)
      Filter.atTop (nhds (10 / 1046529 : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (marginalGateBound n 10 : ℝ) /
      (marginalGateBound n 2 : ℝ)) Filter.atTop (nhds (1 / 116281 : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ => (marginalSlotBound n 10 : ℝ) /
      (marginalSlotBound n 2 : ℝ)) Filter.atTop (nhds (5 / 116281 : ℝ)) := by
  have I2 : marginalIncrement 2 = 9 := by norm_num [marginalIncrement]
  have I10 : marginalIncrement 10 = 1046529 := by norm_num [marginalIncrement]
  have g2 := PCA.t_gate 2
  have g10 := PCA.t_gate 10
  have s2 := PCA.t_slot 2 (by norm_num)
  have s10 := PCA.t_slot 10 (by norm_num)
  rw [I2] at g2 s2
  rw [I10] at g10 s10
  push_cast at s2 s10
  refine ⟨g2, g10, s2, s10, ?_, ?_⟩
  · have := g10.div g2 (by norm_num)
    convert this using 1
    · funext n
      have : (4 : ℝ) ^ n ≠ 0 := by positivity
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ this]
    · norm_num
  · have := s10.div s2 (by norm_num)
    refine (Filter.Tendsto.congr' ?_ this).trans (le_of_eq (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (4 : ℝ) ^ n ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ h2, mul_div_mul_right _ _ h1]
