-- Prove2me | solution 1 for SqrtQueries.fact_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:28:10.896344+00:00
-- url     : https://prove2.me/submissions/0fa77f98-62de-4b83-a295-bc8e7c15a1d9

import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ext

set_option autoImplicit false
set_option maxHeartbeats 800000

open Matrix

private theorem sqrt_simple_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (lam : n → ℂ) (hlam : Function.Injective lam)
    (A : Matrix n n ℂ) (hA : A * A = Matrix.diagonal lam) :
    A = Matrix.diagonal (fun i => A i i) := by
  have hcomm : A * Matrix.diagonal lam = Matrix.diagonal lam * A := by
    rw [← hA, mul_assoc]
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · have hentry := congrArg (fun M : Matrix n n ℂ => M i j) hcomm
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hne : lam j - lam i ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      exact hij (hlam h).symm
    have hzero : A i j * (lam j - lam i) = 0 := by
      rw [mul_sub, mul_comm (A i j) (lam i), sub_eq_zero]
      exact hentry
    have hz : A i j = 0 := (mul_eq_zero.mp hzero).resolve_right hne
    simp [hij, hz]

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (lam : n → ℂ) (hlam : Function.Injective lam)
    (L : Matrix n n ℂ) (hL : L * L = Matrix.diagonal lam) (U : Matrix n n ℂ)
    (hU : U = W * Matrix.diagonal lam * Wᴴ) :
    (∀ V : Matrix n n ℂ, V * V = U ↔
      ∃ σ : n → ℂ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ V = W * Matrix.diagonal σ * L * Wᴴ) ∧
    (∀ V : Matrix n n ℂ, V * V = U → ∀ v : n → ℂ, v ≠ 0 →
      ((∃ μ : ℂ, V *ᵥ v = μ • v) ↔ (∃ c : ℂ, U *ᵥ v = c • v))) := by
  classical
  have hWl : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hW)
  have hWr : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hW)
  have hconj_mul (A B : Matrix n n ℂ) :
      (Wᴴ * A * W) * (Wᴴ * B * W) = Wᴴ * (A * B) * W := by
    calc
      _ = Wᴴ * A * (W * Wᴴ) * B * W := by simp only [mul_assoc]
      _ = _ := by rw [hWr]; simp only [mul_one, mul_assoc]
  have hback_mul (A B : Matrix n n ℂ) :
      (W * A * Wᴴ) * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
    calc
      _ = W * A * (Wᴴ * W) * B * Wᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hWl]; simp only [mul_one, mul_assoc]
  have hrestore (A : Matrix n n ℂ) : W * (Wᴴ * A * W) * Wᴴ = A := by
    calc
      _ = (W * Wᴴ) * A * (W * Wᴴ) := by simp only [mul_assoc]
      _ = A := by rw [hWr]; simp
  have hbase : Wᴴ * U * W = Matrix.diagonal lam := by
    rw [hU]
    calc
      _ = (Wᴴ * W) * Matrix.diagonal lam * (Wᴴ * W) := by simp only [mul_assoc]
      _ = _ := by rw [hWl]; simp
  have hconj_sq (V : Matrix n n ℂ) (hV : V * V = U) :
      (Wᴴ * V * W) * (Wᴴ * V * W) = Matrix.diagonal lam := by
    rw [hconj_mul, hV, hbase]
  have hLd : L = Matrix.diagonal (fun i => L i i) :=
    sqrt_simple_diagonal lam hlam L hL
  have hLsq (i : n) : L i i * L i i = lam i := by
    have hh : Matrix.diagonal (fun j => L j j) * Matrix.diagonal (fun j => L j j) =
        Matrix.diagonal lam :=
      (congrArg₂ (fun A B : Matrix n n ℂ => A * B) hLd.symm hLd.symm).trans hL
    simpa only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] using
      congrArg (fun M : Matrix n n ℂ => M i i) hh
  have hmulL (σ : n → ℂ) : Matrix.diagonal σ * L =
      Matrix.diagonal (fun i => σ i * L i i) := by
    calc
      _ = Matrix.diagonal σ * Matrix.diagonal (fun i => L i i) :=
        congrArg (fun A : Matrix n n ℂ => Matrix.diagonal σ * A) hLd
      _ = _ := Matrix.diagonal_mul_diagonal _ _
  constructor
  · intro V
    constructor
    · intro hV
      let X : Matrix n n ℂ := Wᴴ * V * W
      have hXX : X * X = Matrix.diagonal lam := hconj_sq V hV
      have hXd : X = Matrix.diagonal (fun i => X i i) :=
        sqrt_simple_diagonal lam hlam X hXX
      have hsign (i : n) : X i i = L i i ∨ X i i = -(L i i) := by
        apply mul_self_eq_mul_self_iff.mp
        have hh : Matrix.diagonal (fun j => X j j) * Matrix.diagonal (fun j => X j j) =
            Matrix.diagonal lam :=
          (congrArg₂ (fun A B : Matrix n n ℂ => A * B) hXd.symm hXd.symm).trans hXX
        have hs : X i i * X i i = lam i := by
          simpa only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] using
            congrArg (fun M : Matrix n n ℂ => M i i) hh
        exact hs.trans (hLsq i).symm
      let σ : n → ℂ := fun i => if X i i = L i i then 1 else -1
      refine ⟨σ, ?_, ?_⟩
      · intro i
        dsimp [σ]
        by_cases hi : X i i = L i i
        · exact Or.inl (if_pos hi)
        · exact Or.inr (if_neg hi)
      · have hxL : X = Matrix.diagonal σ * L := by
          rw [hmulL]
          refine hXd.trans ?_
          apply congrArg Matrix.diagonal
          funext i
          dsimp [σ]
          by_cases h : X i i = L i i
          · simp [h]
          · simpa [h] using (hsign i).resolve_left h
        calc
          V = W * X * Wᴴ := (hrestore V).symm
          _ = W * (Matrix.diagonal σ * L) * Wᴴ := by rw [hxL]
          _ = W * Matrix.diagonal σ * L * Wᴴ := by simp only [mul_assoc]
    · rintro ⟨σ, hσ, rfl⟩
      have hDL : (Matrix.diagonal σ * L) * (Matrix.diagonal σ * L) =
          Matrix.diagonal lam := by
        calc
          _ = Matrix.diagonal (fun i => σ i * L i i) * Matrix.diagonal (fun i => σ i * L i i) :=
            congrArg₂ (fun A B : Matrix n n ℂ => A * B) (hmulL σ) (hmulL σ)
          _ = Matrix.diagonal (fun i => (σ i * L i i) * (σ i * L i i)) :=
            Matrix.diagonal_mul_diagonal _ _
          _ = Matrix.diagonal lam := by
            ext i j
            by_cases hij : i = j
            · subst j
              simp only [Matrix.diagonal_apply_eq]
              rcases hσ i with hi | hi
              · simpa only [hi, one_mul] using hLsq i
              · simpa only [hi, neg_one_mul, neg_mul_neg] using hLsq i
            · simp [hij]
      calc
        _ = W * ((Matrix.diagonal σ * L) * (Matrix.diagonal σ * L)) * Wᴴ := by
          simpa only [mul_assoc] using hback_mul (Matrix.diagonal σ * L) (Matrix.diagonal σ * L)
        _ = W * Matrix.diagonal lam * Wᴴ := by rw [hDL]
        _ = U := hU.symm
  · intro V hV v hv
    constructor
    · rintro ⟨μ, hμ⟩
      refine ⟨μ * μ, ?_⟩
      calc
        U *ᵥ v = V *ᵥ (V *ᵥ v) := by rw [Matrix.mulVec_mulVec, hV]
        _ = (μ * μ) • v := by rw [hμ, Matrix.mulVec_smul, hμ, smul_smul]
    · rintro ⟨c, hc⟩
      let X : Matrix n n ℂ := Wᴴ * V * W
      let y : n → ℂ := Wᴴ *ᵥ v
      have hWy : W *ᵥ y = v := by
        dsimp [y]
        rw [Matrix.mulVec_mulVec, hWr, Matrix.one_mulVec]
      have hy : y ≠ 0 := by
        intro hy0
        apply hv
        rw [← hWy, hy0, Matrix.mulVec_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      change y i ≠ 0 at hi
      have hyc : Matrix.diagonal lam *ᵥ y = c • y := by
        calc
          _ = (Wᴴ * U * W) *ᵥ y := by rw [hbase]
          _ = Wᴴ *ᵥ (U *ᵥ (W *ᵥ y)) := by simp only [Matrix.mulVec_mulVec, mul_assoc]
          _ = c • y := by rw [hWy, hc, Matrix.mulVec_smul]
      have hcoordinate (j : n) : lam j * y j = c * y j := by
        simpa only [Matrix.mulVec_diagonal, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using congrFun hyc j
      have hic : lam i = c := mul_right_cancel₀ hi (hcoordinate i)
      have hXd : X = Matrix.diagonal (fun j => X j j) :=
        sqrt_simple_diagonal lam hlam X (hconj_sq V hV)
      have hxEigen : X *ᵥ y = X i i • y := by
        funext j
        change (X *ᵥ y) j = X i i * y j
        have hentry : (X *ᵥ y) j = X j j * y j := by
          calc
            _ = (Matrix.diagonal (fun k => X k k) *ᵥ y) j :=
              congrArg (fun A : Matrix n n ℂ => (A *ᵥ y) j) hXd
            _ = _ := Matrix.mulVec_diagonal _ _ _
        rw [hentry]
        by_cases hj : y j = 0
        · simp [hj]
        · have hjc : lam j = c := mul_right_cancel₀ hj (hcoordinate j)
          have hji : j = i := hlam (hjc.trans hic.symm)
          subst j
          rfl
      refine ⟨X i i, ?_⟩
      calc
        V *ᵥ v = (W * X * Wᴴ) *ᵥ v := by rw [hrestore V]
        _ = W *ᵥ (X *ᵥ y) := by dsimp [y]; simp only [Matrix.mulVec_mulVec, mul_assoc]
        _ = W *ᵥ (X i i • y) := by rw [hxEigen]
        _ = X i i • v := by rw [Matrix.mulVec_smul, hWy]
