-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_20_gordan
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:29:31.416931+00:00
-- url     : https://prove2.me/submissions/d015d295-8cfb-441b-980c-a2df57b9894d

import Mathlib
import Definitions.hex_0c.hex_88.Def_StengelZeroSum_Supplement_Gordan20

open Matrix

open StengelZeroSum
open StengelZeroSum.Supplement

/-- **Gordan's Theorem (20)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Proposition 4, eq. (20), p.9
("the following Theorem (20) of Gordan"): for every `A ∈ ℝ^{m×n}`,
`∄ x ∈ ℝ^n : Ax = 0, x ≥ 0, x ≠ 0  ⇔  ∃ y ∈ ℝ^m : y⊤A > 0⊤`.

**Formalization Note** The equivalence is the definition `Gordan20 A` (componentwise
inequalities, `y⊤A > 0⊤` strict in every component). `0 < m`, `0 < n` are the standing
assumption (p.4). -/
theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) : Gordan20 A := by
      classical
      unfold Gordan20
      constructor
      · intro hno
        set S : Set (Fin m → ℝ) := (Matrix.mulVecLin A) '' stdSimplex ℝ (Fin n) with hS
        have hconv : Convex ℝ S := (convex_stdSimplex ℝ (Fin n)).linear_image _
        have hcomp : IsCompact S :=
          (isCompact_stdSimplex ℝ (Fin n)).image (LinearMap.continuous_of_finiteDimensional _)
        have h0 : (0 : Fin m → ℝ) ∉ S := by
          rintro ⟨x, hx, hx0⟩
          apply hno
          refine ⟨x, ?_, fun i => hx.1 i, ?_⟩
          · simpa using hx0
          · intro h
            have := hx.2
            rw [h] at this
            simp at this
        obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed h0
        refine ⟨fun i => - f (Pi.single i 1), fun j => ?_⟩
        have hf : ∀ v : Fin m → ℝ, f v = ∑ i, v i * f (Pi.single i 1) := by
          intro v
          conv_lhs => rw [pi_eq_sum_univ' v]
          simp [map_sum, map_smul]
        have hmem : A *ᵥ Pi.single j 1 ∈ S := ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, rfl⟩
        have h1 := hfu _ hmem
        rw [hf] at h1
        simp only [map_zero] at hu
        have : (fun i => - f (Pi.single i 1)) ᵥ* A = fun j => - ∑ i, (A *ᵥ Pi.single j 1) i * f (Pi.single i 1) := by
          ext j
          simp [vecMul, dotProduct, mulVec_single_one, mul_comm]
        rw [this]
        linarith
      · rintro ⟨y, hy⟩ ⟨x, hAx, hx0, hxne⟩
        have h1 : y ⬝ᵥ (A *ᵥ x) = 0 := by rw [hAx]; simp
        rw [dotProduct_mulVec] at h1
        obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
          by_contra h; push_neg at h; exact hxne (funext h)
        have hpos : 0 < (y ᵥ* A) ⬝ᵥ x := by
          unfold dotProduct
          apply Finset.sum_pos' (fun i _ => mul_nonneg (hy i).le (hx0 i))
          exact ⟨k, Finset.mem_univ _, mul_pos (hy k) (lt_of_le_of_ne (hx0 k) (Ne.symm hk))⟩
        linarith
