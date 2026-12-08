-- Prove2me | solution 1 for RGC.two_lift_charpoly_of_signing
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:31:25.574966+00:00
-- url     : https://prove2.me/submissions/aae44648-8a1b-4d87-87a4-a822354ef336

import Definitions.hex_46.hex_22.Def_RGC_Graphs
import Definitions.hex_c6.hex_30.Def_RGC_Signings
import Definitions.hex_d0.hex_a9.Def_RGC_Lifts

open scoped Classical
open Matrix

open RGC

lemma rgc_det_block_sym {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B C : Matrix n n R) : (fromBlocks B C C B).det = (B + C).det * (B - C).det := by
  have h : (fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) R) * fromBlocks B C C B *
      (fromBlocks 1 (-1) 0 1 : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks (B + C) 0 C (B - C) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_zero, add_zero, zero_add]
    congr 1 <;> abel
  have h1 : (fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) R).det = 1 := by
    rw [det_fromBlocks_zero₂₁]; simp
  have h2 : (fromBlocks 1 (-1) 0 1 : Matrix (n ⊕ n) (n ⊕ n) R).det = 1 := by
    rw [det_fromBlocks_zero₂₁]; simp
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, h1, h2, one_mul, mul_one, det_fromBlocks_zero₁₂] at this
  exact this

theorem solution (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (s : Sym2 α → ℤ) (hs : IsEdgeSigning G s) :
    (twoLiftAdjMatrix G s).charpoly =
      (G.adjMatrix ℤ).charpoly * (signedAdjMatrix G s).charpoly := by
  set e : α × Bool ≃ α ⊕ α := (Equiv.prodComm α Bool).trans (Equiv.boolProdEquivSum α) with he
  set P : Matrix α α ℤ := Matrix.of fun u w => if G.Adj u w ∧ s (Sym2.mk u w) = 1 then 1 else 0
    with hP
  set Q : Matrix α α ℤ := Matrix.of fun u w => if G.Adj u w ∧ ¬ s (Sym2.mk u w) = 1 then 1 else 0
    with hQ
  have hblk : reindex e e (twoLiftAdjMatrix G s) = fromBlocks P Q Q P := by
    ext (i | i) (j | j) <;>
      simp [he, hP, hQ, twoLiftAdjMatrix, Equiv.boolProdEquivSum]
  have hadj : charmatrix P + -Q.map Polynomial.C = charmatrix (G.adjMatrix ℤ) := by
    ext u w
    by_cases huw : u = w
    · subst huw; simp [hP, hQ]
    · by_cases ha : G.Adj u w <;> by_cases hsu : s (Sym2.mk u w) = 1 <;>
        simp [hP, hQ, huw, ha, hsu, SimpleGraph.adjMatrix_apply]
  have hsgn : charmatrix P - -Q.map Polynomial.C = charmatrix (signedAdjMatrix G s) := by
    ext u w
    by_cases huw : u = w
    · subst huw; simp [hP, hQ, signedAdjMatrix]
    · by_cases ha : G.Adj u w
      · rcases hs _ ((SimpleGraph.mem_edgeSet G).2 ha) with h1 | h1
        · simp [hP, hQ, huw, ha, h1, signedAdjMatrix]
        · simp [hP, hQ, huw, ha, h1, signedAdjMatrix]
      · simp [hP, hQ, huw, ha, signedAdjMatrix]
  rw [← charpoly_reindex e, hblk, charpoly, charmatrix_fromBlocks, rgc_det_block_sym,
    hadj, hsgn]
  rfl
