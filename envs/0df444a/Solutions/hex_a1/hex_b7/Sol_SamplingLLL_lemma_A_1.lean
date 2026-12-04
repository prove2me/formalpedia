-- Prove2me | solution 1 for SamplingLLL.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:01:44.461987+00:00
-- url     : https://prove2.me/submissions/0cd9059f-284c-4d26-87d0-a77b09c2367b

import Mathlib

open Filter Topology Matrix

theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (ν μ q : Ω → ℝ) (P S : Matrix Ω Ω ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hP : ∀ x y, 0 ≤ P x y) (hS : ∀ x y, 0 ≤ S x y) (hPS : ∀ x, ∑ y, (P x y + S x y) = 1)
    (hq : ∀ x, 0 ≤ q x) (hfix : q = ν + q ᵥ* P) (hout : q ᵥ* S = μ) :
    Tendsto (fun t : ℕ => ∑ x, (ν ᵥ* P ^ t) x) atTop (𝓝 0) ∧
    (∀ y, HasSum (fun j : ℕ => ((ν ᵥ* P ^ j) ᵥ* S) y) (μ y)) ∧
    (∀ x, Summable (fun j : ℕ => (ν ᵥ* P ^ j) x) ∧ ∑' j : ℕ, (ν ᵥ* P ^ j) x ≤ q x) ∧
    (∀ δ : ℝ, 0 < δ → (∀ x, δ ≤ ∑ y, S x y) → ∀ x, ∑' j : ℕ, (ν ᵥ* P ^ j) x = q x) := by
  -- one step of the chain
  have hstep : ∀ (v : Ω → ℝ) (T : ℕ), v ᵥ* P ^ (T + 1) = (v ᵥ* P ^ T) ᵥ* P := by
    intro v T; rw [pow_succ, Matrix.vecMul_vecMul]
  have hnn : ∀ (v : Ω → ℝ) (M : Matrix Ω Ω ℝ), (∀ x, 0 ≤ v x) → (∀ x y, 0 ≤ M x y) →
      ∀ y, 0 ≤ (v ᵥ* M) y := by
    intro v M hv hM y
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (hM x y)
  have hpow : ∀ (v : Ω → ℝ), (∀ x, 0 ≤ v x) → ∀ T x, 0 ≤ (v ᵥ* P ^ T) x := by
    intro v hv T
    induction T with
    | zero => simpa using hv
    | succ T ih => rw [hstep]; exact hnn _ _ ih hP
  -- mass balance: one step splits the mass between `P` and `S`
  have hmass : ∀ v : Ω → ℝ, ∑ y, (v ᵥ* P) y + ∑ y, (v ᵥ* S) y = ∑ x, v x := by
    intro v
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun y x => v x * S x y), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib, hPS x, mul_one]
  have hSsum : ∀ v : Ω → ℝ, ∑ y, (v ᵥ* S) y = ∑ x, v x * ∑ y, S x y := by
    intro v
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  -- q = Σ_{j<T} ν P^j + q P^T
  have hdec : ∀ T : ℕ, ∀ x, q x = ∑ j ∈ Finset.range T, (ν ᵥ* P ^ j) x + (q ᵥ* P ^ T) x := by
    intro T
    induction T with
    | zero => intro x; simp
    | succ T ih =>
      intro x
      rw [ih x, Finset.sum_range_succ, hstep]
      have h1 : q ᵥ* P ^ T = ν ᵥ* P ^ T + (q ᵥ* P ^ T) ᵥ* P := by
        conv_lhs => rw [hfix]
        rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← pow_succ']
        rw [pow_succ]
      have h1x := congrFun h1 x
      rw [Pi.add_apply] at h1x
      linarith
  have hle : ∀ T x, ∑ j ∈ Finset.range T, (ν ᵥ* P ^ j) x ≤ q x := by
    intro T x
    have := hdec T x
    have := hpow q hq T x
    linarith
  have hsum : ∀ x, Summable (fun j : ℕ => (ν ᵥ* P ^ j) x) := fun x =>
    summable_of_sum_range_le (fun j => hpow ν hν j x) (fun T => hle T x)
  set G : Ω → ℝ := fun x => ∑' j : ℕ, (ν ᵥ* P ^ j) x with hG
  set h : Ω → ℝ := q - G with hh
  have hT : ∀ x, Tendsto (fun T : ℕ => (q ᵥ* P ^ T) x) atTop (𝓝 (h x)) := by
    intro x
    have h1 := (hsum x).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun T : ℕ => q x - ∑ j ∈ Finset.range T, (ν ᵥ* P ^ j) x) atTop
        (𝓝 (q x - G x)) := tendsto_const_nhds.sub h1
    refine h2.congr fun T => ?_
    have := hdec T x
    linarith
  have hh0 : ∀ x, 0 ≤ h x := fun x => ge_of_tendsto' (hT x) fun T => hpow q hq T x
  have hinv : h ᵥ* P = h := by
    funext y
    have hA : Tendsto (fun T : ℕ => (q ᵥ* P ^ (T + 1)) y) atTop (𝓝 (h y)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hT y)
    have hB : Tendsto (fun T : ℕ => (q ᵥ* P ^ (T + 1)) y) atTop (𝓝 ((h ᵥ* P) y)) := by
      have hc : ∀ T : ℕ, ∑ x, (q ᵥ* P ^ T) x * P x y = (q ᵥ* P ^ (T + 1)) y := by
        intro T; rw [hstep]; rfl
      exact (tendsto_finsetSum _ fun x _ => (hT x).mul_const (P x y)).congr hc
    exact tendsto_nhds_unique hB hA
  have hhS : ∑ y, (h ᵥ* S) y = 0 := by
    have := hmass h
    rw [hinv] at this
    linarith
  have hhS0 : ∀ y, (h ᵥ* S) y = 0 := by
    intro y
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn h S hh0 hS y).mp hhS y (Finset.mem_univ _)
  have hqGh : q = G + h := by rw [hh]; abel
  have hHas : ∀ y, HasSum (fun j : ℕ => ((ν ᵥ* P ^ j) ᵥ* S) y) (μ y) := by
    intro y
    have h1 : HasSum (fun j : ℕ => ((ν ᵥ* P ^ j) ᵥ* S) y) ((G ᵥ* S) y) := by
      simp only [Matrix.vecMul, dotProduct]
      exact hasSum_sum fun x _ => ((hsum x).hasSum).mul_right _
    have h2 : μ y = (G ᵥ* S) y := by
      rw [← hout, hqGh, Matrix.add_vecMul, Pi.add_apply, hhS0, add_zero]
    rw [h2]; exact h1
  refine ⟨?_, hHas, fun x => ⟨hsum x, Real.tsum_le_of_sum_range_le (fun j => hpow ν hν j x)
    (fun T => hle T x)⟩, ?_⟩
  · -- total mass: m_T + Σ_{j<T} Σ_y (ν P^j S) y = 1
    have htel : ∀ T : ℕ, ∑ x, (ν ᵥ* P ^ T) x +
        ∑ j ∈ Finset.range T, ∑ y, ((ν ᵥ* P ^ j) ᵥ* S) y = 1 := by
      intro T
      induction T with
      | zero => simpa using hν1
      | succ T ih =>
        rw [Finset.sum_range_succ, hstep]
        have := hmass (ν ᵥ* P ^ T)
        linarith
    have hall : HasSum (fun j : ℕ => ∑ y, ((ν ᵥ* P ^ j) ᵥ* S) y) (∑ y, μ y) :=
      hasSum_sum fun y _ => hHas y
    rw [hμ1] at hall
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hall.tendsto_sum_nat
    rw [sub_self] at this
    refine this.congr fun T => ?_
    have := htel T
    linarith
  · intro δ hδ hSδ x
    have hzero : ∑ x, h x * ∑ y, S x y = 0 := by rw [← hSsum]; exact hhS
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (hh0 x) (Finset.sum_nonneg fun y _ => hS x y)).mp hzero x (Finset.mem_univ _)
    have hpos : 0 < ∑ y, S x y := lt_of_lt_of_le hδ (hSδ x)
    have hx0 : h x = 0 := by
      rcases mul_eq_zero.mp hx with h0 | h0
      · exact h0
      · exact absurd h0 hpos.ne'
    have : q x = G x + h x := by rw [hqGh]; rfl
    show G x = q x
    linarith
