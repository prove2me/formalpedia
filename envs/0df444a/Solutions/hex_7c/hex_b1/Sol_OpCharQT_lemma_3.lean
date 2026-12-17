-- Prove2me | solution 1 for OpCharQT.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:05:26.32622+00:00
-- url     : https://prove2.me/submissions/09012e73-eb96-426b-84b1-7b5fdc0c6621

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic

set_option autoImplicit false

open OpCharQT

private lemma K_diag (μ : Z22) : K μ = Matrix.diagonal (fun ν => k10 ν ^ μ.1.val * k01 ν ^ μ.2.val) := rfl

private lemma abs_kk (μ : Z22) (ν : Fin 4) : |k10 ν ^ μ.1.val * k01 ν ^ μ.2.val| = 1 := by
  have h1 : |k10 ν| = 1 := by fin_cases ν <;> simp [k10]
  have h2 : |k01 ν| = 1 := by fin_cases ν <;> simp [k01]
  rw [abs_mul, abs_pow, abs_pow, h1, h2, one_pow, one_pow, mul_one]

/-- The entries of a target matrix have the absolute values of the entries of `M θ r`. -/
private lemma abs_corrTarget (θ : ℝ) (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22)
    (i j : Fin 4) : |corrTarget θ m₁ r μ m₂ i j| = |M θ r i j| := by
  unfold corrTarget C
  rw [K_diag, K_diag, K_diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]
  have h10 : ∀ ν, |k10 ν| = 1 := by intro ν; fin_cases ν <;> simp [k10]
  have h01 : ∀ ν, |k01 ν| = 1 := by intro ν; fin_cases ν <;> simp [k01]
  simp only [abs_mul, abs_pow, h10, h01, one_pow, one_mul, mul_one]

private lemma row_bound (θ : ℝ) (hθ : 0 < θ ∧ θ ≤ Real.pi / 4) (r : Fin 3) (i : Fin 3) :
    |M θ r i.castSucc (0 : Fin 3).castSucc| + |M θ r i.castSucc (1 : Fin 3).castSucc| +
      |M θ r i.castSucc (2 : Fin 3).castSucc| ≤ Real.cos θ + Real.sin θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos])
  have hcs : 1 ≤ Real.cos θ + Real.sin θ := by
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith [mul_nonneg hc hs]
  fin_cases r <;> fin_cases i <;>
    simp [M, M0, blockR, Rz, Rx, Matrix.mul_apply, Fin.sum_univ_four, abs_of_nonneg hc,
      abs_of_nonneg hs] <;> linarith

private lemma pair_bound (θ : ℝ) (hθ : 0 < θ ∧ θ ≤ Real.pi / 4) (r : Fin 3) (i t t' : Fin 3)
    (htt : t ≠ t') :
    |M θ r i.castSucc t.castSucc| + |M θ r i.castSucc t'.castSucc| ≤ Real.cos θ + Real.sin θ := by
  have h := row_bound θ hθ r i
  have hsum : ∑ j : Fin 3, |M θ r i.castSucc j.castSucc| ≤ Real.cos θ + Real.sin θ := by
    rw [Fin.sum_univ_three]
    exact h
  have hpair : |M θ r i.castSucc t.castSucc| + |M θ r i.castSucc t'.castSucc| =
      ∑ j ∈ ({t, t'} : Finset (Fin 3)), |M θ r i.castSucc j.castSucc| := (Finset.sum_pair (f := fun j => |M θ r i.castSucc j.castSucc|) htt).symm
  rw [hpair]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => abs_nonneg _)) hsum

theorem solution (θ : ℝ) (hθ : 0 < θ ∧ θ ≤ Real.pi / 4) (N : ℕ) (hN : 1 ≤ N) :
    IsGreatest {x : ℝ | ∃ (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22),
        m₁.length + 1 + m₂.length = N ∧ ∃ s s' t t' : Fin 3, s ≠ s' ∧ t ≠ t' ∧
          x = |chshMat (corrTarget θ m₁ r μ m₂) s s' t t'|}
      (2 * Real.sqrt 2 * Real.cos (θ - Real.pi / 4)) := by
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos])
  have hval : 2 * Real.sqrt 2 * Real.cos (θ - Real.pi / 4) = 2 * (Real.cos θ + Real.sin θ) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have e : 2 * Real.sqrt 2 * (Real.cos θ * (Real.sqrt 2 / 2) + Real.sin θ * (Real.sqrt 2 / 2)) =
        (Real.sqrt 2 * Real.sqrt 2) * (Real.cos θ + Real.sin θ) := by ring
    rw [e, h2]
  rw [hval]
  constructor
  · -- the value is attained
    refine ⟨List.replicate (N - 1) 0, 1, (0, 1), [], ?_, 1, 0, 0, 1, by decide, by decide, ?_⟩
    · simp only [List.length_replicate, List.length_nil, add_zero]
      omega
    · have hv1 : vartheta (List.replicate (N - 1) 0) = 0 := by
        simp [vartheta]
      have hv2 : vartheta [] = 0 := by simp [vartheta]
      have hent : ∀ i j : Fin 4, corrTarget θ (List.replicate (N - 1) 0) 1 (0, 1) [] i j =
          k01 i * M θ 1 i j := by
        intro i j
        unfold corrTarget C
        rw [hv1, hv2, K_diag, K_diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]
        have hval1 : ZMod.val (1 : ZMod 2) = 1 := rfl
        simp [hval1]
      unfold chshMat
      rw [hent, hent, hent, hent]
      simp [M, M0, blockR, Rz, k01, Matrix.mul_apply, Fin.sum_univ_four]
      rw [abs_of_nonneg (by linarith)]
      ring
  · -- upper bound
    rintro x ⟨m₁, r, μ, m₂, -, s, s', t, t', hss, htt, rfl⟩
    unfold chshMat
    have key : ∀ i j : Fin 3, |corrTarget θ m₁ r μ m₂ i.castSucc j.castSucc| =
        |M θ r i.castSucc j.castSucc| := fun i j => abs_corrTarget θ m₁ r μ m₂ _ _
    have h1 := pair_bound θ hθ r s t t' htt
    have h2 := pair_bound θ hθ r s' t t' htt
    calc |corrTarget θ m₁ r μ m₂ s.castSucc t.castSucc + corrTarget θ m₁ r μ m₂ s.castSucc t'.castSucc +
          corrTarget θ m₁ r μ m₂ s'.castSucc t.castSucc - corrTarget θ m₁ r μ m₂ s'.castSucc t'.castSucc|
        ≤ |corrTarget θ m₁ r μ m₂ s.castSucc t.castSucc| + |corrTarget θ m₁ r μ m₂ s.castSucc t'.castSucc| +
          |corrTarget θ m₁ r μ m₂ s'.castSucc t.castSucc| + |corrTarget θ m₁ r μ m₂ s'.castSucc t'.castSucc| := by
          set a1 := corrTarget θ m₁ r μ m₂ s.castSucc t.castSucc
          set a2 := corrTarget θ m₁ r μ m₂ s.castSucc t'.castSucc
          set a3 := corrTarget θ m₁ r μ m₂ s'.castSucc t.castSucc
          set a4 := corrTarget θ m₁ r μ m₂ s'.castSucc t'.castSucc
          have e1 : |a1 + a2 + a3 - a4| ≤ |a1 + a2 + a3| + |a4| := by
            have := abs_add_le (a1 + a2 + a3) (-a4)
            rwa [abs_neg, ← sub_eq_add_neg] at this
          have e2 := abs_add_le (a1 + a2) a3
          have e3 := abs_add_le a1 a2
          linarith
      _ = |M θ r s.castSucc t.castSucc| + |M θ r s.castSucc t'.castSucc| +
          |M θ r s'.castSucc t.castSucc| + |M θ r s'.castSucc t'.castSucc| := by
          rw [key, key, key, key]
      _ ≤ 2 * (Real.cos θ + Real.sin θ) := by linarith
