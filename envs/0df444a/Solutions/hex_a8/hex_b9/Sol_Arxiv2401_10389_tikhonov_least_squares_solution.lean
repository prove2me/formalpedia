-- Prove2me | solution 1 for Arxiv2401_10389.tikhonov_least_squares_solution
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T15:16:35.420901+00:00
-- url     : https://prove2.me/submissions/12f80140-0853-4de0-88b4-3c3042e57244

import Definitions.hex_e4.hex_4c.Def_Arxiv2401_10389_Basic
import Mathlib.Algebra.Star.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Arxiv2401_10389

theorem solution {Ne Ns : ℕ} (hNe : 1 ≤ Ne)
    (R : Matrix (Fin Ne) (Fin Ns) ℂ) (γ : Fin Ns → ℂ) (T : Matrix (Fin Ne) (Fin Ns) ℂ)
    (u₀ : Fin Ne → ℂ) (s : Fin Ne → ℂ) (α : ℝ) (hα : 0 < α)
    (hinv : (normalMatrix (linearOperator R γ T u₀) (secondDiffMatrix (Ne + 1)) α).det ≠ 0) :
    {v : Fin (Ne + 1) → ℂ | ∀ w, tikhonovObjective (linearOperator R γ T u₀)
        (secondDiffMatrix (Ne + 1)) α s v ≤
      tikhonovObjective (linearOperator R γ T u₀) (secondDiffMatrix (Ne + 1)) α s w} =
    {tikhonovSolution (linearOperator R γ T u₀) (secondDiffMatrix (Ne + 1)) α s} := by
  have minimize {ι : Type} [Fintype ι] {p : ℕ} (K : Matrix ι (Fin p) ℂ)
      (L : Matrix (Fin p) (Fin p) ℝ) (α : ℝ) (s : ι → ℂ)
      (hα : 0 < α) (hinv : (normalMatrix K L α).det ≠ 0) :
      {v : Fin p → ℂ | ∀ w, tikhonovObjective K L α s v ≤ tikhonovObjective K L α s w} =
        {tikhonovSolution K L α s} := by
    classical
    let D := L.map (fun t : ℝ => (t : ℂ))
    let A := normalMatrix K L α
    let x := tikhonovSolution K L α s
    let E := tikhonovObjective K L α s
    have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hinv
    have hD : Dᴴ = D.transpose := by
      ext i j
      simp [D, Matrix.conjTranspose_apply]
    have hA : A = Kᴴ * K + (α : ℂ) • (Dᴴ * D) := by rw [hD]; rfl
    have hNx : A *ᵥ x = Kᴴ *ᵥ s := by
      change A *ᵥ (A⁻¹ *ᵥ (Kᴴ *ᵥ s)) = Kᴴ *ᵥ s
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have orth : Kᴴ *ᵥ (s - K *ᵥ x) = (α : ℂ) • (Dᴴ *ᵥ (D *ᵥ x)) := by
      rw [Matrix.mulVec_sub, ← hNx, hA, Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [← Matrix.mulVec_mulVec]
      abel
    have sq_cast {ν : Type} [Fintype ν] (z : ν → ℂ) :
        (sqNorm z : ℂ) = star z ⬝ᵥ z := by
      simp [sqNorm, dotProduct, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    have adj {ν : Type} [Fintype ν] (B : Matrix ν (Fin p) ℂ) (d : Fin p → ℂ) (b : ν → ℂ) :
        star (B *ᵥ d) ⬝ᵥ b = star d ⬝ᵥ (Bᴴ *ᵥ b) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
    have cross (d : Fin p → ℂ) : star (K *ᵥ d) ⬝ᵥ (s - K *ᵥ x) =
        (α : ℂ) * (star (D *ᵥ d) ⬝ᵥ (D *ᵥ x)) := by
      rw [adj, orth, dotProduct_smul, adj]
      rfl
    have cross' (d : Fin p → ℂ) : star (s - K *ᵥ x) ⬝ᵥ (K *ᵥ d) =
        (α : ℂ) * (star (D *ᵥ x) ⬝ᵥ (D *ᵥ d)) := by
      calc
        _ = star (star (K *ᵥ d) ⬝ᵥ (s - K *ᵥ x)) := Matrix.star_dotProduct _ _
        _ = _ := by rw [cross, star_mul, ← Matrix.star_dotProduct]; simp [mul_comm]
    have expansion (d : Fin p → ℂ) :
        E (x + d) = E x + sqNorm (K *ᵥ d) + α * sqNorm (D *ᵥ d) := by
      change sqNorm (s - K *ᵥ (x + d)) + α * sqNorm (D *ᵥ (x + d)) =
        (sqNorm (s - K *ᵥ x) + α * sqNorm (D *ᵥ x)) + sqNorm (K *ᵥ d) + α * sqNorm (D *ᵥ d)
      rw [Matrix.mulVec_add, Matrix.mulVec_add, sub_add_eq_sub_sub]
      let r := s - K *ᵥ x
      change sqNorm (r - K *ᵥ d) + α * sqNorm (D *ᵥ x + D *ᵥ d) =
        (sqNorm r + α * sqNorm (D *ᵥ x)) + sqNorm (K *ᵥ d) + α * sqNorm (D *ᵥ d)
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_add, Complex.ofReal_mul, sq_cast, star_sub, star_add,
        sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add]
      rw [cross d, cross' d]
      ring
    have nonneg {ν : Type} [Fintype ν] (z : ν → ℂ) : 0 ≤ sqNorm z :=
      Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (z i))
    have zero_of_sq {ν : Type} [Fintype ν] (z : ν → ℂ) (hz : sqNorm z = 0) : z = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun (i : ν) (_ : i ∈ Finset.univ) => Complex.normSq_nonneg (z i))).mp hz
      exact funext fun i => Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
    ext v
    change (∀ w, E v ≤ E w) ↔ v = x
    constructor
    · intro hv
      let d := v - x
      have hx : x + d = v := by dsimp [d]; abel
      have he := expansion d
      rw [hx] at he
      have hle := hv x
      have hk := nonneg (K *ᵥ d)
      have hl := mul_nonneg hα.le (nonneg (D *ᵥ d))
      have hkd := zero_of_sq (K *ᵥ d) (by linarith)
      have hld := zero_of_sq (D *ᵥ d) (by
        have hmul : α * sqNorm (D *ᵥ d) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hα.ne')
      have hAd : A *ᵥ d = 0 := by
        rw [hA, Matrix.add_mulVec, Matrix.smul_mulVec]
        simp [← Matrix.mulVec_mulVec, hkd, hld]
      apply sub_eq_zero.mp
      change d = 0
      calc
        d = (A⁻¹ * A) *ᵥ d := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hAd, Matrix.mulVec_zero]
    · rintro rfl w
      have he := expansion (w - x)
      rw [show x + (w - x) = w by abel] at he
      linarith [nonneg (K *ᵥ (w - x)), mul_nonneg hα.le (nonneg (D *ᵥ (w - x)))]
  exact minimize _ _ _ _ hα hinv
