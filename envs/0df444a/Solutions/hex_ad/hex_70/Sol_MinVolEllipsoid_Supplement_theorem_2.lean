-- Prove2me | solution 1 for MinVolEllipsoid.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:12:17.936044+00:00
-- url     : https://prove2.me/submissions/bee85991-4051-4adf-8eeb-5a4ed0b39f6f

import Mathlib
import Definitions.hex_6e.hex_f5.Def_ConvexOptimization_ellipsoidBody
import Definitions.hex_84.hex_ea.Def_MinVolEllipsoid_Supplement_polytope
import Definitions.hex_48.hex_83.Def_MinVolEllipsoid_Supplement_Cond11

open MinVolEllipsoid
open MinVolEllipsoid.Supplement

/-- **Theorem 2** (Mittal & Hanasusanto, *Finding Minimum Volume Circumscribing Ellipsoids Using
Generalized Copositive Programming*, arXiv:1807.07507v4, Theorem 2, display (11), p.10).

Let `𝒫 = {x ∈ ℝᴷ : Sx ≤ t}` (10) be a polytope that satisfies Assumption 1 (compact, convex,
full-dimensional, p.1). Consider any `A ∈ 𝕊ᴷ₊₊` and `b ∈ ℝᴷ`. Then the ellipsoid `ℰ(A, b)` contains
`𝒫` if there exist `N ∈ ℝ^{J×J}_+`, `F ∈ 𝕊ᴷ`, `g ∈ ℝᴷ`, `h ∈ ℝ` such that

`[F g; g⊤ h − 1] ⪯ −[−S⊤; t⊤] N [−S t]`   and   `[F g A; g⊤ h b⊤; A b 𝕀] ⪰ 0`.   (11)

**Formalization Note** The dimension is `n` (the paper's `K`) and `J` is `Fin m`. "Full-dimensional"
is `(interior P).Nonempty`. `ℰ(A, b)` is the published `ConvexOptimization.ellipsoidBody A b`;
`A ∈ 𝕊ᴷ₊₊` is `A.PosDef`. The conditions (11), with `N ≥ 0` entrywise and `F ∈ 𝕊ᴷ`, are
`Cond11 S t A b N F g h`. The implication is one-directional, as printed. -/
theorem solution {n m : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ)
    (hPc : IsCompact (polytope S t)) (hPcv : Convex ℝ (polytope S t))
    (hPi : (interior (polytope S t)).Nonempty)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (b : Fin n → ℝ)
    (hcert : ∃ (N : Matrix (Fin m) (Fin m) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
      (h : ℝ), Cond11 S t A b N F g h) :
    polytope S t ⊆ ConvexOptimization.ellipsoidBody A b := by
      open Matrix in
      (
        obtain ⟨N, F, g, h, hN, hF, hP1, hP2⟩ := hcert
        intro x hx
        simp only [polytope, Set.mem_ofPred_eq] at hx
        show (A *ᵥ x + b) ⬝ᵥ (A *ᵥ x + b) ≤ 1
        have hAs : Aᵀ = A := hA.1
        set y : Fin n ⊕ Unit → ℝ := Sum.elim x (fun _ => 1) with hy
        have hSy : calS S t *ᵥ y = t - S *ᵥ x := by
          funext j
          simp [calS, y, mulVec, dotProduct, Fintype.sum_sum_type]
          ring
        have hv : 0 ≤ calS S t *ᵥ y := by
          rw [hSy]; intro j; have := hx j; simp only [Pi.sub_apply, Pi.zero_apply]; linarith
        have key1 : y ⬝ᵥ (((calS S t)ᵀ * N * calS S t) *ᵥ y)
            = (calS S t *ᵥ y) ⬝ᵥ (N *ᵥ (calS S t *ᵥ y)) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        have hNnn : 0 ≤ (calS S t *ᵥ y) ⬝ᵥ (N *ᵥ (calS S t *ᵥ y)) := by
          apply Finset.sum_nonneg
          intro i _
          apply mul_nonneg (hv i)
          simp only [mulVec, dotProduct]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hN i j) (hv j)
        have hB : ∀ c : ℝ, y ⬝ᵥ (MinVolEllipsoid.borderedMatrix F g g c *ᵥ y)
            = x ⬝ᵥ (F *ᵥ x) + 2 * (g ⬝ᵥ x) + c := by
          intro c
          simp [MinVolEllipsoid.borderedMatrix, y, dotProduct, mulVec,
            Fintype.sum_sum_type]
          simp only [mul_add, Finset.sum_add_distrib]
          rw [show ∑ a, x a * g a = ∑ a, g a * x a from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
          ring
        have h1 := hP1.dotProduct_mulVec_nonneg y
        simp only [star_trivial, sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg, key1, hB] at h1
        set u : Fin n → ℝ := -(A *ᵥ x + b) with hu
        set w : (Fin n ⊕ Unit) ⊕ Fin n → ℝ := Sum.elim y u with hw
        have hD : MinVolEllipsoid.stackAb A b *ᵥ y = A *ᵥ x + b := by
          funext i
          simp [MinVolEllipsoid.stackAb, y, mulVec, dotProduct, Fintype.sum_sum_type]
        have hC : (Matrix.of fun i j => Sum.elim (fun k => A k j) (fun _ => b j) i :
            Matrix (Fin n ⊕ Unit) (Fin n) ℝ) = (MinVolEllipsoid.stackAb A b)ᵀ := by
          ext i j
          rcases i with k | k
          · simp [MinVolEllipsoid.stackAb]
            exact congrFun (congrFun hAs.symm k) j
          · simp [MinVolEllipsoid.stackAb]
        have h2 := hP2.dotProduct_mulVec_nonneg w
        simp only [star_trivial, MinVolEllipsoid.ineq3Right, hC, hw, fromBlocks_mulVec,
          sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, hB, one_mulVec,
          dotProduct_add, mulVec_transpose, hD] at h2
        rw [dotProduct_comm y (u ᵥ* _), ← dotProduct_mulVec, hD] at h2
        rw [show u ⬝ᵥ A *ᵥ x + u ⬝ᵥ b = u ⬝ᵥ (A *ᵥ x + b) from (dotProduct_add _ _ _).symm] at h2
        simp only [hu, dotProduct_neg, neg_dotProduct, neg_neg] at h2
        linarith)
