-- Prove2me | solution 1 for GeomDL.Filters.eq_24_lap_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T15:36:45.350349+00:00
-- url     : https://prove2.me/submissions/74355c5a-3d33-4904-8ae4-38b2f48251f4

import Mathlib
import Definitions.hex_fa.hex_a1.Def_GeomDL_Filters_Defs

open GeomDL GeomDL.Filters
open Matrix

namespace P2MHole01_178ecec5
theorem solution {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u i : Fin n) :
  lap W u i = (if i = u then ∑ k : Fin n, W u k else (0 : ℝ)) - W u i := by
  simp [lap, SpectralSparsify.Sampling.lapMat, SpectralSparsify.Sampling.degMat,
        SpectralSparsify.Sampling.adjMat, SpectralSparsify.Sampling.wDegree,
        Matrix.diagonal_apply, Matrix.of]
  by_cases h : i = u
  · subst h
    simp
    exact congrArg (fun f : Fin n → Fin n → ℝ => f i i) (Equiv.refl_apply (W : Fin n → Fin n → ℝ))
  · have h' : u ≠ i := Ne.symm h
    simp [h, h']
    exact congrArg (fun f : Fin n → Fin n → ℝ => f u i) (Equiv.refl_apply (W : Fin n → Fin n → ℝ))
end P2MHole01_178ecec5

-- riskiest
/-- Entrywise expansion of one entry of `lap W` (no `X`, no product):
`(lap W) u i = (if i = u then ∑ k, W u k else 0) - W u i`,
from `lap W = lapMat W = degMat W - adjMat W` with `degMat = diagonal (wDegree W)`,
`adjMat = of W`, `wDegree W u = ∑ k, W u k`. -/
theorem lapEntry {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u i : Fin n) :
    (lap W) u i = (if i = u then (∑ k : Fin n, W u k) else 0) - W u i := by
  (first | exact P2MHole01_178ecec5.solution W u i | (apply P2MHole01_178ecec5.solution <;> assumption))

namespace P2MHole02_a52d995c
theorem solution {n d : ℕ} (f : Fin n → ℝ) (u : Fin n) (X : Fin n → Fin d → ℝ) :
  ∑ i : Fin n, ((if i = u then ∑ k : Fin n, f k else (0 : ℝ)) - f i) • X i =
    (∑ k : Fin n, f k) • X u - ∑ i : Fin n, f i • X i := by
  have h₀ : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ u → ((if i = u then ∑ k : Fin n, f k else (0 : ℝ)) • X i) = 0 := by
    intro i _ hi
    rw [if_neg hi, zero_smul]
  have hsum : ∑ i : Fin n, ((if i = u then ∑ k : Fin n, f k else (0 : ℝ)) - f i) • X i =
      ∑ i : Fin n, ((if i = u then ∑ k : Fin n, f k else (0 : ℝ)) • X i - f i • X i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = u
    · rw [if_pos h]
      simp [sub_eq_add_neg, add_smul, neg_smul, zero_smul]
    · rw [if_neg h]
      simp [sub_eq_add_neg, add_smul, neg_smul, zero_smul]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_eq_single u h₀ (fun h => False.elim (h (Finset.mem_univ u)))]
  simp
end P2MHole02_a52d995c

/-- Generic algebraic row-split, stated over plain variables (no `lap`, no `nbhd`):
the diagonal part of `∑ i, ((if i = u then ∑ k, f k else 0) - f i) • X i` collects to
`(∑ k, f k) • X u` and the remainder is `∑ i, f i • X i`. -/
theorem sumSplit {n d : ℕ} (f : Fin n → ℝ) (u : Fin n) (X : Fin n → Fin d → ℝ) :
    (∑ i : Fin n, ((if i = u then (∑ k : Fin n, f k) else 0) - f i) • X i) =
      (∑ k : Fin n, f k) • X u - ∑ i : Fin n, f i • X i := by
  (first | exact P2MHole02_a52d995c.solution f u X | (apply P2MHole02_a52d995c.solution <;> assumption))

/-- `nbhdSum`: summing the weights `W u ·` over the neighbourhood `𝒩_u = {v : W u v ≠ 0}`
gives the full weighted degree: `∑ v ∈ 𝒩_u, W u v = ∑ v, W u v` (outside `𝒩_u` the weights are 0). -/
theorem nbhdSum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    (∑ v ∈ nbhd W u, W u v) = ∑ v, W u v := by
  rw [nbhd, Finset.sum_filter (fun v => W u v ≠ 0)]
  exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp_all)

/-- `nbhdSumSmul`: the same extension for the vector-valued sum:
`∑ v ∈ 𝒩_u, W u v • X v = ∑ v, W u v • X v`. -/
theorem nbhdSumSmul {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin n) : (∑ v ∈ nbhd W u, W u v • X v) = ∑ v, W u v • X v := by
  rw [nbhd, Finset.sum_filter (fun v => W u v ≠ 0)]
  exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> simp_all)

/-- §4.6, p. 62, (24): row `u` of `ΔX` is `∑_{v∈𝒩_u} w_uv (x_u − x_v)`, and equals the local
aggregation `φ(x_u, X_{𝒩_u}) = d_u x_u − ∑_{v∈𝒩_u} w_uv x_v` with `d_u = ∑_v w_uv`.
Rows of `X ∈ ℝ^{n×d}` are the node features `x_u`. -/
theorem solution {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (u : Fin n) :
    (lap W * X) u = ∑ v ∈ nbhd W u, W u v • (X u - X v) ∧
      (lap W * X) u = (∑ v, W u v) • X u - ∑ v ∈ nbhd W u, W u v • X v := by
  -- row of the product: a sum of scalar multiples of rows
  have hMul : (lap W * X) u = ∑ i : Fin n, (lap W) u i • X i := by
    ext j
    simp [Matrix.mul_apply]
  -- rewrite each entry by lapEntry
  have hEntry : (∑ i : Fin n, (lap W) u i • X i) =
      (∑ i : Fin n, ((if i = u then (∑ k : Fin n, W u k) else 0) - W u i) • X i) :=
    Finset.sum_congr rfl (fun i _ => by rw [lapEntry W u i])
  -- collect the diagonal part (generic algebra, instantiated at f := W u)
  have hSplit : (∑ i : Fin n, ((if i = u then (∑ k : Fin n, W u k) else 0) - W u i) • X i) =
      (∑ k : Fin n, W u k) • X u - ∑ i : Fin n, W u i • X i :=
    sumSplit (W u) u X
  -- the middle form
  have hMid : (lap W * X) u = (∑ k : Fin n, W u k) • X u - ∑ i : Fin n, W u i • X i := by
    rw [hMul, hEntry, hSplit]
  constructor
  · -- Part 1: move the middle form over 𝒩_u and regather as `w • (x_u - x_v)`
    rw [hMid, (nbhdSum W u).symm, (nbhdSumSmul W X u).symm, Finset.sum_smul,
        ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun v _ => by rw [← smul_sub])]
  · -- Part 2: middle form with the second sum restricted to 𝒩_u
    rw [hMid, nbhdSumSmul W X u]
