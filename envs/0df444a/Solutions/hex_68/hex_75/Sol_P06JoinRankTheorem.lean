-- Prove2me | solution 1 for P06JoinRankTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:21:07.354721+00:00
-- url     : https://prove2.me/submissions/959a9ca1-6324-4302-9de3-6f9940e66984

import Definitions.hex_d8.hex_fd.Def_P06JoinRank

namespace P06JoinRank
open MvPolynomial
variable {K L R : Type} [Field K] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

private noncomputable def tabulate (f : Finset L → K) : MvPolynomial L K :=
  ∑ A : Finset L, C (f A) * ∏ i : L, if i ∈ A then X i else 1 - X i

private theorem tabulate_eval (f : Finset L → K) (B : Finset L) :
    eval (bits K B) (tabulate f) = f B := by
  rw [tabulate, map_sum, Finset.sum_eq_single B]
  · rw [map_mul, eval_C, map_prod]
    suffices (∏ i : L, eval (bits K B) (if i ∈ B then X i else 1 - X i)) = 1 by
      rw [this, mul_one]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ B <;> simp [hi,bits]
  · intro A _ hAB
    rw [map_mul, map_prod]
    apply mul_eq_zero_of_right
    obtain ⟨i,hi⟩ : ∃ i : L, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra! h
      exact hAB (Finset.ext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [bits]
  · simp

private theorem attainable (K : Type) [Field K] (N : L → Finset R) :
    Products K N (family N).card := by
  let U := ↥(family N)
  let e : U ≃ Fin (family N).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let label : Finset L → U := fun A => ⟨A.biUnion N, Finset.mem_image.mpr ⟨A,Finset.mem_univ _,rfl⟩⟩
  refine ⟨fun i => tabulate (fun A => if e (label Aᶜ) = i then 1 else 0),
          fun i => tabulate (fun Y => if (e.symm i).1 ⊆ Y then 1 else 0), ?_⟩
  intro A Y
  simp only [tabulate_eval, compl_compl]
  rw [Finset.sum_eq_single (e (label A))]
  · simp [join, label]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem rank_bound (N : L → Finset R) {d : ℕ} (h : Products K N d) :
    (join K N).rank ≤ d := by
  obtain ⟨p,q,h⟩ := h
  let P : Matrix (Finset L) (Fin d) K := Matrix.of fun A i => eval (bits K Aᶜ) (p i)
  let Q : Matrix (Fin d) (Finset R) K := Matrix.of fun i Y => eval (bits K Y) (q i)
  have hmul : join K N = P * Q := by
    ext A Y
    rw [Matrix.mul_apply]
    exact h A Y
  rw [hmul]
  exact (Matrix.rank_mul_le_left P Q).trans (by simpa using P.rank_le_card_width)

private theorem independent (K : Type) [Field K] (N : L → Finset R) :
    (family N).card ≤ (join K N).rank := by
  let V := ↥(family N)
  have pre : ∀ u : V, ∃ A : Finset L, A.biUnion N = u.val := by
    intro u
    obtain ⟨A,_,hA⟩ := Finset.mem_image.mp u.property
    exact ⟨A,hA⟩
  let row : V → Finset L := fun i => (pre i).choose
  let col : V → Finset R := fun i => i.val
  let size : V → ℕ := fun i => (col i).card
  let M := (join K N).submatrix row col
  have entry (i j : V) : M i j = if col i ⊆ col j then 1 else 0 := by
    change (if (row i).biUnion N ⊆ col j then (1:K) else 0) = _
    rw [show (row i).biUnion N = col i from (pre i).choose_spec]
  have hu : M.BlockTriangular size := by
    intro i j hij
    rw [entry, if_neg]
    exact fun h => not_le_of_gt hij (Finset.card_le_card h)
  have blocks (k : ℕ) : M.toSquareBlock size k = 1 := by
    ext i j
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply, entry]
    have hsub : col i.val ⊆ col j.val ↔ i = j := by
      constructor
      · intro h
        have hc : (col j.val).card ≤ (col i.val).card := le_of_eq (j.property.trans i.property.symm)
        exact Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le h hc))
      · rintro rfl
        exact Finset.Subset.refl _
    simp only [hsub]
  have hd : M.det ≠ 0 := by
    rw [hu.det]
    simp [blocks]
  have hh : (family N).card = Fintype.card V := (Fintype.card_coe _).symm
  rw [hh, ← Matrix.rank_of_det_ne_zero hd]
  exact Matrix.rank_submatrix_le _ _ _
end P06JoinRank

open P06JoinRank
theorem solution : ∀ (K L R : Type) [Field K] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (N : L → Finset R),
    (P06JoinRank.join K N).rank = (P06JoinRank.family N).card ∧
    IsLeast {d | P06JoinRank.Products K N d} (P06JoinRank.family N).card := by
  intro K L R _ _ _ _ _ N
  have h := attainable K N
  have lb := independent K N
  exact ⟨le_antisymm (rank_bound N h) lb, h, fun _ hd => lb.trans (rank_bound N hd)⟩
