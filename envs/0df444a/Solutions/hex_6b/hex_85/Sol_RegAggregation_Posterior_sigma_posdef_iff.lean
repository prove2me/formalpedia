-- Prove2me | solution 1 for RegAggregation.Posterior.sigma_posdef_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:42:17.578888+00:00
-- url     : https://prove2.me/submissions/26e5a898-9eb3-472a-b373-3ee30ddf9cdf

import Mathlib
import Definitions.hex_fc.hex_d0.Def_RegAggregation_Posterior_Model

open RegAggregation.Posterior Matrix

lemma rag_qf (K : ℕ) (θ : Fin 3 → ℝ) (x : Option (Fin K) → ℝ) :
    star x ⬝ᵥ (evidenceCov K θ *ᵥ x) =
      x none ^ 2 + 2 * θ 1 * x none * (∑ k, x (some k)) +
        (θ 1 - θ 2) * (∑ k, x (some k) ^ 2) + θ 2 * (∑ k, x (some k)) ^ 2 := by
  have h : ∀ k : Fin K, ∑ l, (if k = l then θ 1 else θ 2) * x (some l) =
      (θ 1 - θ 2) * x (some k) + θ 2 * ∑ l, x (some l) := by
    intro k
    have : ∀ l, (if k = l then θ 1 else θ 2) * x (some l) =
        (if k = l then (θ 1 - θ 2) * x (some l) else 0) + θ 2 * x (some l) := by
      intro l; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum]
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_option, evidenceCov, h]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have e : ∑ k, x (some k) * ((θ 1 - θ 2) * x (some k)) =
      (θ 1 - θ 2) * ∑ k, x (some k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e]; ring

lemma rag_herm (K : ℕ) (θ : Fin 3 → ℝ) : (evidenceCov K θ).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [evidenceCov, eq_comm]

theorem solution (K : ℕ) (hK : 2 ≤ K) (θ : Fin 3 → ℝ) :
    (RegAggregation.Posterior.evidenceCov K θ).PosDef ↔
      ((K : ℝ) * θ 1 ^ 2 - θ 1) / ((K : ℝ) - 1) < θ 2 ∧ θ 2 < θ 1 := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpos⟩
    set a : Fin K := ⟨0, by omega⟩
    set b : Fin K := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    set f : Fin K → ℝ := fun k => (if k = a then 1 else 0) - (if k = b then 1 else 0)
    have hfS : ∑ k, f k = 0 := by simp [f, Finset.sum_sub_distrib]
    have hfT : ∑ k, f k ^ 2 = 2 := by
      have : ∀ k, f k ^ 2 = (if k = a then 1 else 0) + (if k = b then 1 else 0) := by
        intro k; simp only [f]; split_ifs <;> simp_all
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    have h1 := hpos (x := fun i => Option.elim i 0 f) (by
      intro h; have := congrFun h (some a); simp [f, hab] at this)
    rw [rag_qf] at h1
    simp only [Option.elim] at h1
    rw [hfS, hfT] at h1
    have h2 := hpos (x := fun i => Option.elim i (-(θ 1 * K)) (fun _ => 1)) (by
      intro h; have := congrFun h (some a); simp at this)
    rw [rag_qf] at h2
    simp only [Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, one_pow, mul_one] at h2
    refine ⟨?_, by nlinarith⟩
    rw [div_lt_iff₀ hK1]
    have hKpos : (0 : ℝ) < K := by linarith
    nlinarith
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hK1] at h1
    refine ⟨rag_herm K θ, fun x hx => ?_⟩
    rw [rag_qf]
    set S := ∑ k, x (some k)
    set T := ∑ k, x (some k) ^ 2
    have hCS : S ^ 2 ≤ K * T := by
      simpa [S, T] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => x (some k)))
    have hKpos : (0 : ℝ) < K := by linarith
    have hc : 0 < (θ 1 - θ 2) + K * (θ 2 - θ 1 ^ 2) := by nlinarith
    have key : K * (x none ^ 2 + 2 * θ 1 * x none * S + (θ 1 - θ 2) * T + θ 2 * S ^ 2) =
        K * (x none + θ 1 * S) ^ 2 + (θ 1 - θ 2) * (K * T - S ^ 2) +
          ((θ 1 - θ 2) + K * (θ 2 - θ 1 ^ 2)) * S ^ 2 := by ring
    by_contra hneg
    rw [not_lt] at hneg
    have hle : K * (x none ^ 2 + 2 * θ 1 * x none * S + (θ 1 - θ 2) * T + θ 2 * S ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hKpos.le hneg
    rw [key] at hle
    have t1 : 0 ≤ K * (x none + θ 1 * S) ^ 2 := by positivity
    have t2 : 0 ≤ (θ 1 - θ 2) * (K * T - S ^ 2) := mul_nonneg (by linarith) (by linarith)
    have t3 : 0 ≤ ((θ 1 - θ 2) + K * (θ 2 - θ 1 ^ 2)) * S ^ 2 := by positivity
    have hS2 : ((θ 1 - θ 2) + K * (θ 2 - θ 1 ^ 2)) * S ^ 2 = 0 := by linarith
    have hS : S = 0 := by
      rcases mul_eq_zero.mp hS2 with h | h
      · linarith
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hT2 : (θ 1 - θ 2) * (K * T - S ^ 2) = 0 := by linarith
    have hT : T = 0 := by
      rcases mul_eq_zero.mp hT2 with h | h
      · linarith
      · rw [hS] at h; have := mul_eq_zero.mp (by simpa using h : (K : ℝ) * T = 0)
        rcases this with h' | h'
        · linarith
        · exact h'
    have hy : ∀ k, x (some k) = 0 := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x (some i)))).mp hT k
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have h0t : K * (x none + θ 1 * S) ^ 2 = 0 := by linarith
    rw [hS, mul_zero, add_zero] at h0t
    have h0 : x none = 0 := by
      rcases mul_eq_zero.mp h0t with h | h
      · linarith
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    apply hx
    funext i
    cases i with
    | none => exact h0
    | some k => exact hy k
