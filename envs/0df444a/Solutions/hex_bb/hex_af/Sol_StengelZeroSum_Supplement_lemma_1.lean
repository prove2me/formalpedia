-- Prove2me | solution 1 for StengelZeroSum.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:17:27.540276+00:00
-- url     : https://prove2.me/submissions/b5ab48ae-60f8-442c-af11-623be603e1cd

import Mathlib
open Matrix

theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (¬ ∃ x : Fin n → ℝ, A *ᵥ x = b) ↔ ∃ y : Fin m → ℝ, y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 := by
  constructor
  · intro h
    -- b is not in the range of the linear map `A.mulVecLin`
    have hb : b ∉ LinearMap.range A.mulVecLin := by
      rintro ⟨x, hx⟩
      exact h ⟨x, by rw [← hx, Matrix.mulVecLin_apply]⟩
    -- hence some functional annihilating the range is nonzero at b
    obtain ⟨φ, hφ, hφb⟩ : ∃ φ : Module.Dual ℝ (Fin m → ℝ),
        φ ∈ (LinearMap.range A.mulVecLin).dualAnnihilator ∧ φ b ≠ 0 := by
      by_contra hc
      have hzero : ∀ φ : Module.Dual ℝ (Fin m → ℝ),
          φ ∈ (LinearMap.range A.mulVecLin).dualAnnihilator → φ b = 0 := by
        intro φ hφ
        by_contra hne
        exact hc ⟨φ, hφ, hne⟩
      exact hb ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
        (LinearMap.range A.mulVecLin) b).mp hzero)
    have hann : ∀ w ∈ LinearMap.range A.mulVecLin, φ w = 0 :=
      Iff.mp (Submodule.mem_dualAnnihilator (W := LinearMap.range A.mulVecLin) φ) hφ
    -- represent `φ` by a vector `y` via the standard basis, so that `φ w = y ⬝ᵥ w`
    let y : Fin m → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
    have hy : ∀ w : Fin m → ℝ, y ⬝ᵥ w = φ w := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ φ w, dotProduct]
      simp only [smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine ⟨y, ?_, ?_⟩
    · -- `y` annihilates every column of `A`
      ext j
      rw [Pi.zero_apply, Matrix.vecMul_apply, hy]
      exact hann (A.col j)
        ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
    · rw [hy b]
      exact hφb
  · rintro ⟨y, hy, hyb⟩ ⟨x, hx⟩
    exact hyb (by rw [← hx, Matrix.dotProduct_mulVec, hy]; simp)
