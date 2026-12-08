-- Prove2me | solution 1 for GlobalTheory.KeyFourth.det_blocks_lower
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:46:18.216482+00:00
-- url     : https://prove2.me/submissions/479bfbed-52af-4c7a-b5cd-e3df6f6e6786

import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

open scoped BigOperators

theorem solution {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (m : J → ℕ)
    (g : ∀ τ, Matrix (Fin (m τ)) (Fin (m τ)) S) (hz : ∀ τ i j, i < j → g τ i j = 0) {n : ℕ}
    (e : Fin n ≃ Σ τ : J, Fin (m τ)) :
    ((Matrix.blockDiagonal' g).submatrix e e).det = ∏ x : (Σ τ : J, Fin (m τ)), g x.1 x.2 x.2 := by
  classical
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  rw [Matrix.det_submatrix_equiv_self]
  rw [(Matrix.blockTriangular_blockDiagonal' g).det_fintype]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  let ek : Fin (m k) ≃ {x : (Σ τ : J, Fin (m τ)) // x.1 = k} :=
    Equiv.ofBijective (fun i => ⟨⟨k, i⟩, rfl⟩)
      ⟨by
        intro i j h
        simpa using congrArg Subtype.val h,
       by
        rintro ⟨⟨t, i⟩, ht⟩
        dsimp at ht
        subst t
        exact ⟨i, rfl⟩⟩
  have hblock : ((Matrix.blockDiagonal' g).toSquareBlock Sigma.fst k).submatrix ek ek = g k := by
    ext i j
    change Matrix.blockDiagonal' g ⟨k, i⟩ ⟨k, j⟩ = g k i j
    simp
  rw [← Matrix.det_submatrix_equiv_self ek, hblock]
  exact Matrix.det_of_isLowerTriangular (g k) (fun {_ _} h => hz k _ _ h)

