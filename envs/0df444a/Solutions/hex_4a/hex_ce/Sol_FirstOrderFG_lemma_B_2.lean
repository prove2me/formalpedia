-- Prove2me | solution 1 for FirstOrderFG.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:28:34.038756+00:00
-- url     : https://prove2.me/submissions/750ba722-0e8b-4fd7-9252-fcf7a7e7f8e7

import Mathlib
import Definitions.hex_f6.hex_25.Def_FirstOrderFG_Dphi0
import Definitions.hex_5d.hex_cd.Def_FirstOrderFG_Dphi

open FirstOrderFG

namespace FOFGAux

theorem L1 (c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u) :
    c * (1 - u) - (u - 1 - Real.log u) ≤ c ^ 2 / 2 := by
  have h1 : Real.log (u * (1 + c)) = Real.log u + Real.log (1 + c) :=
    Real.log_mul hu.ne' (by linarith)
  have h2 : Real.log (u * (1 + c)) ≤ u * (1 + c) - 1 :=
    Real.log_le_sub_one_of_pos (by nlinarith)
  have h3 := Real.le_log_one_add_of_nonneg hc
  have h4 : c - c ^ 2 / 2 ≤ 2 * c / (c + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hc 3]
  nlinarith

theorem L2 (c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u) :
    (1 - u) * c - (u * Real.log u - u + 1) ≤ c ^ 2 := by
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = Real.exp (-c) := ⟨_, rfl⟩
  have hu0p : 0 < u0 := by rw [hu0]; exact Real.exp_pos _
  have h1 : Real.log (u0 / u) ≤ u0 / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (u0 / u) = -c - Real.log u := by
    rw [Real.log_div hu0p.ne' hu.ne', hu0, Real.log_exp]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hu.le
  have h4 : u * (u0 / u - 1) = u0 - u := by field_simp
  rw [h4] at h3
  have h5 : u0 ≤ (1 + c)⁻¹ := by
    rw [hu0, Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp c])
  have h6 : (1 + c)⁻¹ ≤ 1 - c + c ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hc 3]
  nlinarith

theorem L3 (c v : ℝ) (hc : 0 ≤ c) (hc8 : c ≤ 1 / 8) (hv : 0 < v) :
    c * (v - 1) - (v - 1 - Real.log v) ≤ c ^ 2 := by
  have h1 : Real.log (v * (1 - c)) = Real.log v + Real.log (1 - c) :=
    Real.log_mul hv.ne' (by linarith)
  have h2 : Real.log (v * (1 - c)) ≤ v * (1 - c) - 1 :=
    Real.log_le_sub_one_of_pos (by nlinarith)
  have h3 : -c - c ^ 2 ≤ Real.log (1 - c) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    obtain ⟨x, hx⟩ : ∃ x, x = c + c ^ 2 := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have h4 := Real.quadratic_le_exp_of_nonneg hx0
    have e : -c - c ^ 2 = -x := by rw [hx]; ring
    rw [e, Real.exp_neg]
    have hA1 : 1 ≤ (1 + c) ^ 2 := by nlinarith
    have hA2 : 7 / 8 ≤ (1 + c) ^ 2 * (1 - c) := by nlinarith
    have hpoly : 1 ≤ (1 - c) * (1 + x + x ^ 2 / 2) := by
      have e2 : (1 - c) * (1 + x + x ^ 2 / 2) = 1 + c ^ 2 * ((1 + c) ^ 2 * (1 - c) / 2 - c) := by
        rw [hx]; ring
      rw [e2]
      have : 0 ≤ c ^ 2 * ((1 + c) ^ 2 * (1 - c) / 2 - c) :=
        mul_nonneg (sq_nonneg c) (by linarith)
      linarith
    have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
    have h5 : (Real.exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2)⁻¹ := inv_anti₀ hpos h4
    have h6 : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - c := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      exact hpoly
    linarith
  nlinarith

theorem part1_nonneg (y p : ℝ) (hy : 0 < y) (hp : 0 < p) :
    0 ≤ y * Real.log (y / p) - y + p := by
  have h1 : Real.log (p / y) ≤ p / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (p / y) = -Real.log (y / p) := by
    rw [← Real.log_inv, inv_div]
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hy.le
  have h4 : y * (p / y - 1) = p - y := by field_simp
  rw [h4] at h3
  linarith

theorem part2_nonneg (y p : ℝ) (hy : y < 1) (hp : p < 1) :
    0 ≤ (p - y) / (1 - p) - Real.log ((1 - y) / (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have h1 : Real.log ((1 - y) / (1 - p)) ≤ (1 - y) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)
  have h2 : (1 - y) / (1 - p) - 1 = (p - y) / (1 - p) := by
    field_simp
    ring
  linarith

theorem bb (p u g θ P2 : ℝ) (hp : 0 < p) (hu : 0 < u) (hg : 0 ≤ g) (hθ : 0 < θ)
    (hP2 : 0 ≤ P2) :
    (p - p * u) * g - 1 / θ * ((p * u * Real.log u - p * u + p) + P2) ≤ θ * p * g ^ 2 := by
  have key := L2 (θ * g) u (by positivity) hu
  have e : (p - p * u) * g - 1 / θ * ((p * u * Real.log u - p * u + p) + P2) =
      (p / θ) * ((1 - u) * (θ * g) - (u * Real.log u - u + 1)) - P2 / θ := by
    field_simp
    ring
  have e2 : θ * p * g ^ 2 = (p / θ) * (θ * g) ^ 2 := by
    field_simp
  rw [e, e2]
  have h1 := mul_le_mul_of_nonneg_left key (show 0 ≤ p / θ by positivity)
  have h2 : 0 ≤ P2 / θ := by positivity
  linarith

theorem ba (q v g θ P1 : ℝ) (hq : 0 < q) (hv : 0 < v) (hg : 0 ≤ g) (hθ : 0 < θ)
    (hθ8 : θ ≤ 1 / 8) (hgq : g * q ≤ 1) (hP1 : 0 ≤ P1) :
    (q * (v - 1)) * g - 1 / θ * (P1 + (v - 1 - Real.log v)) ≤ θ * q ^ 2 * g ^ 2 := by
  have hc8 : θ * q * g ≤ 1 / 8 := by
    have : θ * (g * q) ≤ θ * 1 := mul_le_mul_of_nonneg_left hgq hθ.le
    nlinarith
  have key := L3 (θ * q * g) v (by positivity) hc8 hv
  have e : (q * (v - 1)) * g - 1 / θ * (P1 + (v - 1 - Real.log v)) =
      (1 / θ) * ((θ * q * g) * (v - 1) - (v - 1 - Real.log v)) - P1 / θ := by
    field_simp
    ring
  have e2 : θ * q ^ 2 * g ^ 2 = (1 / θ) * (θ * q * g) ^ 2 := by
    field_simp
  rw [e, e2]
  have h1 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 / θ by positivity)
  have h2 : 0 ≤ P1 / θ := by positivity
  linarith

end FOFGAux

theorem solution (p g a θ : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hg : 0 ≤ g) (ha : 0 < a)
    (hθ : 0 < θ) :
    (∀ y ∈ Set.Ioo (0 : ℝ) 1, (p - y) * g - 1 / a * Dphi0 y p ≤ a / 2 * p ^ 2 * g ^ 2) ∧
    (θ ≤ 1 / 8 → g ≤ 1 / (1 - p) →
      ∀ y ∈ Set.Ioo (0 : ℝ) 1, (p - y) * g - 1 / θ * Dphi y p ≤ θ * min p ((1 - p) ^ 2) * g ^ 2) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hq : 0 < 1 - p := by linarith
  refine ⟨?_, ?_⟩
  · rintro y ⟨hy0, hy1⟩
    unfold Dphi0
    obtain ⟨u, hu⟩ : ∃ u, u = y / p := ⟨_, rfl⟩
    rw [← hu]
    have hu0 : 0 < u := by rw [hu]; positivity
    have hy' : y = p * u := by rw [hu]; field_simp
    have key := FOFGAux.L1 (a * p * g) u (by positivity) hu0
    have e : (p - y) * g - 1 / a * (u - 1 - Real.log u) =
        (1 / a) * ((a * p * g) * (1 - u) - (u - 1 - Real.log u)) := by
      rw [hy']
      field_simp
    have e2 : a / 2 * p ^ 2 * g ^ 2 = (1 / a) * ((a * p * g) ^ 2 / 2) := by
      field_simp
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  · rintro hθ8 hg1 y ⟨hy0, hy1⟩
    have hgq : g * (1 - p) ≤ 1 := (le_div_iff₀ hq).mp hg1
    have hP1 := FOFGAux.part1_nonneg y p hy0 hp0
    have hP2 := FOFGAux.part2_nonneg y p hy1 hp1
    have hA : (p - y) * g - 1 / θ * Dphi y p ≤ θ * p * g ^ 2 := by
      unfold Dphi
      obtain ⟨P2, hP2e⟩ : ∃ P2, P2 = (p - y) / (1 - p) - Real.log ((1 - y) / (1 - p)) := ⟨_, rfl⟩
      rw [← hP2e] at hP2 ⊢
      obtain ⟨u, hu⟩ : ∃ u, u = y / p := ⟨_, rfl⟩
      rw [← hu]
      have hu0 : 0 < u := by rw [hu]; positivity
      have hy' : y = p * u := by rw [hu]; field_simp
      rw [hy']
      exact FOFGAux.bb p u g θ P2 hp0 hu0 hg hθ hP2
    have hB : (p - y) * g - 1 / θ * Dphi y p ≤ θ * (1 - p) ^ 2 * g ^ 2 := by
      unfold Dphi
      obtain ⟨P1, hP1e⟩ : ∃ P1, P1 = y * Real.log (y / p) - y + p := ⟨_, rfl⟩
      rw [← hP1e] at hP1 ⊢
      obtain ⟨v, hv⟩ : ∃ v, v = (1 - y) / (1 - p) := ⟨_, rfl⟩
      rw [← hv]
      have hv0 : 0 < v := by rw [hv]; exact div_pos (by linarith) hq
      have h1 : (p - y) / (1 - p) = v - 1 := by
        rw [hv]
        field_simp
        ring
      have h2 : p - y = (1 - p) * (v - 1) := by
        rw [← h1]
        field_simp
      rw [h1, h2]
      exact FOFGAux.ba (1 - p) v g θ P1 hq hv0 hg hθ hθ8 hgq hP1
    rcases min_choice p ((1 - p) ^ 2) with h | h <;> rw [h]
    · exact hA
    · exact hB
