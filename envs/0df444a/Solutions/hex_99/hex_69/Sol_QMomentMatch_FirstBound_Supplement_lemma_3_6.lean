-- Prove2me | solution 1 for QMomentMatch.FirstBound.Supplement.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:09:44.224472+00:00
-- url     : https://prove2.me/submissions/d15077d2-a075-46ea-8788-d8f8d2dad00a

import Mathlib
import Definitions.hex_63.hex_0a.Def_QMomentMatch_FirstBound_Basic
import Definitions.hex_16.hex_12.Def_QMomentMatch_FirstBound_Supplement_NewtonCoeff

open QMomentMatch.FirstBound QMomentMatch.FirstBound.Supplement

lemma qmm36_inv_moment (m : ℕ) (hm : 1 ≤ m) (a : ℝ) :
    (m : ℝ) * a * ∑ y : Fin m, binomPmf (m - 1) a y * (1 + ((y : ℕ) : ℝ))⁻¹ =
      1 - (1 - a) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hbin := add_pow a (1 - a) (n + 1)
  rw [show a + (1 - a) = 1 by ring, one_pow, Finset.sum_range_succ'] at hbin
  simp only [Nat.add_sub_cancel, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun y => (↑(n + 1) : ℝ) * a *
    (binomPmf n a y * (1 + (y : ℝ))⁻¹)) (n + 1)]
  have key : ∀ k ∈ Finset.range (n + 1), (↑(n + 1) : ℝ) * a *
      (binomPmf n a k * (1 + (k : ℝ))⁻¹) =
      a ^ (k + 1) * (1 - a) ^ (n - k) * ((n + 1).choose (k + 1) : ℝ) := by
    intro k hk
    have hc : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * (k + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have hk1 : (1 + (k : ℝ)) ≠ 0 := by positivity
    unfold binomPmf
    field_simp
    rw [pow_succ]
    linear_combination (a ^ k * (1 - a) ^ (n - k) * a) * hc
  rw [Finset.sum_congr rfl key]
  simp at hbin
  linarith

theorem solution (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (μ : Fin m × Fin m → ℝ) (hμ : IsProbVec μ)
    (hY : ∀ y : Fin m, ∑ z : Fin m, μ (y, z) = binomPmf (m - 1) a y)
    (hZ : ∀ z : Fin m, ∑ y : Fin m, μ (y, z) = binomPmf (m - 1) b z) :
    ∑ p : Fin m × Fin m, μ p * (1 + ((p.1 : ℕ) : ℝ))⁻¹ = (1 - (1 - a) ^ m) / ((m : ℝ) * a) ∧
    (1 - (1 - a) ^ m) / ((m : ℝ) * a) ≤ 1 / ((m : ℝ) * a) ∧
    ∀ β γ : ℝ, 0 ≤ β → 0 ≤ γ → β + γ ≤ 1 →
      ∑ p : Fin m × Fin m, μ p * ((1 + ((p.1 : ℕ) : ℝ)) ^ (-β) * (1 + ((p.2 : ℕ) : ℝ)) ^ (-γ)) ≤
        ((m : ℝ) * a) ^ (-β) * ((m : ℝ) * b) ^ (-γ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hma : 0 < (m : ℝ) * a := mul_pos hmpos ha
  have hmb : 0 < (m : ℝ) * b := mul_pos hmpos hb
  -- marginal sums
  have hA : ∑ p : Fin m × Fin m, μ p * (1 + ((p.1 : ℕ) : ℝ))⁻¹ =
      ∑ y : Fin m, binomPmf (m - 1) a y * (1 + ((y : ℕ) : ℝ))⁻¹ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hY y, Finset.sum_mul]
  have hB : ∑ p : Fin m × Fin m, μ p * (1 + ((p.2 : ℕ) : ℝ))⁻¹ =
      ∑ z : Fin m, binomPmf (m - 1) b z * (1 + ((z : ℕ) : ℝ))⁻¹ := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hZ z, Finset.sum_mul]
  have eqA : ∑ p : Fin m × Fin m, μ p * (1 + ((p.1 : ℕ) : ℝ))⁻¹ =
      (1 - (1 - a) ^ m) / ((m : ℝ) * a) := by
    rw [hA, eq_div_iff hma.ne', mul_comm, qmm36_inv_moment m hm a]
  have eqB : ∑ p : Fin m × Fin m, μ p * (1 + ((p.2 : ℕ) : ℝ))⁻¹ =
      (1 - (1 - b) ^ m) / ((m : ℝ) * b) := by
    rw [hB, eq_div_iff hmb.ne', mul_comm, qmm36_inv_moment m hm b]
  have leA : (1 - (1 - a) ^ m) / ((m : ℝ) * a) ≤ 1 / ((m : ℝ) * a) := by
    have : 0 ≤ (1 - a) ^ m := pow_nonneg (by linarith) m
    exact div_le_div_of_nonneg_right (by linarith) hma.le
  have leB : (1 - (1 - b) ^ m) / ((m : ℝ) * b) ≤ 1 / ((m : ℝ) * b) := by
    have : 0 ≤ (1 - b) ^ m := pow_nonneg (by linarith) m
    exact div_le_div_of_nonneg_right (by linarith) hmb.le
  have posA : 0 < (1 - (1 - a) ^ m) / ((m : ℝ) * a) := by
    have : (1 - a) ^ m < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    exact div_pos (by linarith) hma
  have posB : 0 < (1 - (1 - b) ^ m) / ((m : ℝ) * b) := by
    have : (1 - b) ^ m < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    exact div_pos (by linarith) hmb
  refine ⟨eqA, leA, ?_⟩
  intro β γ hβ hγ hβγ
  set A := (1 - (1 - a) ^ m) / ((m : ℝ) * a)
  set B := (1 - (1 - b) ^ m) / ((m : ℝ) * b)
  have pt : ∀ p : Fin m × Fin m,
      (1 + ((p.1 : ℕ) : ℝ)) ^ (-β) * (1 + ((p.2 : ℕ) : ℝ)) ^ (-γ) ≤
        A ^ β * B ^ γ * (β / A * (1 + ((p.1 : ℕ) : ℝ))⁻¹ + γ / B * (1 + ((p.2 : ℕ) : ℝ))⁻¹ +
          (1 - β - γ)) := by
    intro p
    set u := (1 + ((p.1 : ℕ) : ℝ))⁻¹
    set v := (1 + ((p.2 : ℕ) : ℝ))⁻¹
    have hu : 0 ≤ u := by positivity
    have hv : 0 ≤ v := by positivity
    have h1 : (1 + ((p.1 : ℕ) : ℝ)) ^ (-β) = u ^ β := by
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
    have h2 : (1 + ((p.2 : ℕ) : ℝ)) ^ (-γ) = v ^ γ := by
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
    have amgm := Real.geom_mean_le_arith_mean3_weighted hβ hγ (by linarith : 0 ≤ 1 - β - γ)
      (div_nonneg hu posA.le) (div_nonneg hv posB.le) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, Real.div_rpow hu posA.le, Real.div_rpow hv posB.le] at amgm
    have hAb : 0 < A ^ β := Real.rpow_pos_of_pos posA β
    have hBg : 0 < B ^ γ := Real.rpow_pos_of_pos posB γ
    rw [h1, h2]
    have e : u ^ β * v ^ γ = A ^ β * B ^ γ * (u ^ β / A ^ β * (v ^ γ / B ^ γ)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc u ^ β / A ^ β * (v ^ γ / B ^ γ) ≤ β * (u / A) + γ * (v / B) + (1 - β - γ) * 1 :=
          by linarith
      _ = _ := by ring
  calc ∑ p : Fin m × Fin m, μ p * ((1 + ((p.1 : ℕ) : ℝ)) ^ (-β) * (1 + ((p.2 : ℕ) : ℝ)) ^ (-γ))
      ≤ ∑ p : Fin m × Fin m, μ p * (A ^ β * B ^ γ * (β / A * (1 + ((p.1 : ℕ) : ℝ))⁻¹ +
          γ / B * (1 + ((p.2 : ℕ) : ℝ))⁻¹ + (1 - β - γ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (pt p) (hμ.1 p)
    _ = A ^ β * B ^ γ * (β / A * (∑ p : Fin m × Fin m, μ p * (1 + ((p.1 : ℕ) : ℝ))⁻¹) +
          γ / B * (∑ p : Fin m × Fin m, μ p * (1 + ((p.2 : ℕ) : ℝ))⁻¹) +
          (1 - β - γ) * ∑ p : Fin m × Fin m, μ p) := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = A ^ β * B ^ γ := by
        rw [eqA, eqB, hμ.2]
        field_simp
        ring
    _ ≤ ((m : ℝ) * a) ^ (-β) * ((m : ℝ) * b) ^ (-γ) := by
        have e1 : ((m : ℝ) * a) ^ (-β) = (1 / ((m : ℝ) * a)) ^ β := by
          rw [Real.rpow_neg hma.le, one_div, Real.inv_rpow hma.le]
        have e2 : ((m : ℝ) * b) ^ (-γ) = (1 / ((m : ℝ) * b)) ^ γ := by
          rw [Real.rpow_neg hmb.le, one_div, Real.inv_rpow hmb.le]
        rw [e1, e2]
        exact mul_le_mul (Real.rpow_le_rpow posA.le leA hβ) (Real.rpow_le_rpow posB.le leB hγ)
          (Real.rpow_nonneg posB.le γ) (Real.rpow_nonneg (by positivity) β)
