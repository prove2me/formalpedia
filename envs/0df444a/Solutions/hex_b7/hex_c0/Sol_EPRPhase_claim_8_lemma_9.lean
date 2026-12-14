-- Prove2me | solution 1 for EPRPhase.claim_8_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:28:59.940483+00:00
-- url     : https://prove2.me/submissions/d33a951f-1901-4ba8-ab00-5e83593e4738

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

namespace P2M_b7c02c38

theorem diag_le_eigDesc_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) (i : ι) : A i i ≤ eigDesc A 0 := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  have hre : A.charpoly.roots.map (RCLike.re : ℝ → ℝ) = A.charpoly.roots := by
    conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
    apply Multiset.map_congr rfl
    intro x _
    simp
  rw [hre] at hsort
  have h0 : eigDesc A 0 = hA.eigenvalues₀ ⟨0, hcard⟩ := by
    unfold eigDesc
    rw [hsort]
    simp [List.getD_eq_getElem?_getD, hcard]
  rw [h0]
  set lmax := hA.eigenvalues₀ ⟨0, hcard⟩ with hlmax
  have hle : ∀ k, hA.eigenvalues k ≤ lmax := by
    intro k
    unfold IsHermitian.eigenvalues
    apply hA.eigenvalues₀_antitone
    exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hAii : A i i = ∑ k, U i k * hA.eigenvalues k * U i k := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal, U]
  have h1 : ∑ k, U i k * U i k = 1 := by
    have := congrFun (congrFun hU i) i
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  calc A i i = ∑ k, U i k * hA.eigenvalues k * U i k := hAii
    _ ≤ ∑ k, U i k * lmax * U i k := by
        apply Finset.sum_le_sum
        intro k _
        have := hle k
        nlinarith [mul_self_nonneg (U i k)]
    _ = lmax * ∑ k, U i k * U i k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = lmax := by rw [h1, mul_one]

open Classical in
/-- The all-right vertex of `T_{L-1}(K_{L,L-1})` has degree at least `L(L-1)`. -/
theorem degree_allRight (L : ℕ) (hL : 2 ≤ L) (R : TokV L (L - 1))
    (hR : R.1 = Finset.univ.map Function.Embedding.inr) :
    L * (L - 1) ≤ (tokenGraph (KLL L) (L - 1)).degree R := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have hcardB : ∀ (x : Fin L) (y : Fin (L - 1)),
      (insert (Sum.inl x) (R.1.erase (Sum.inr y))).card = L - 1 := by
    intro x y
    rw [Finset.card_insert_of_notMem (by simp [hR]), Finset.card_erase_of_mem (by simp [hR])]
    rw [R.2]
    omega
  let f : Fin L × Fin (L - 1) → (tokenGraph (KLL L) (L - 1)).neighborSet R := fun p =>
    ⟨⟨insert (Sum.inl p.1) (R.1.erase (Sum.inr p.2)), hcardB p.1 p.2⟩, by
      rw [SimpleGraph.mem_neighborSet]
      unfold tokenGraph
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ⟨Sum.inr p.2, Sum.inl p.1, ?_, ?_, ?_, ?_⟩⟩
      · intro h
        have := congrArg (fun A : TokV L (L - 1) => Sum.inl p.1 ∈ A.1) h
        simp [hR] at this
      · ext z
        rcases z with z | z
        · simp [hR, Finset.mem_symmDiff]
        · by_cases hz : z = p.2
          · subst hz; simp [hR, Finset.mem_symmDiff]
          · simp [hR, Finset.mem_symmDiff, hz]
      · simp [hR]
      · simp
      · simp⟩
  have hf : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h' : insert (Sum.inl x) (R.1.erase (Sum.inr y)) =
        insert (Sum.inl x') (R.1.erase (Sum.inr y')) := by
      have := congrArg (fun A : (tokenGraph (KLL L) (L - 1)).neighborSet R => A.1.1) h
      simpa [f] using this
    have hx : x = x' := by
      have hmem : Sum.inl x ∈ insert (Sum.inl x') (R.1.erase (Sum.inr y')) := by
        rw [← h']
        exact Finset.mem_insert_self _ _
      simpa [hR] using hmem
    have hy : y = y' := by
      by_contra hne
      have hmem : Sum.inr y ∈ insert (Sum.inl x') (R.1.erase (Sum.inr y')) := by
        simp [hR, hne]
      rw [← h'] at hmem
      simp [hR] at hmem
    rw [hx, hy]
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod] using this

open Classical in
theorem diag_entry_ge (a : ℝ) (ha : 0 ≤ a) (L : ℕ) (hL : 2 ≤ L) (R : TokV L (L - 1))
    (hR : R.1 = Finset.univ.map Function.Embedding.inr) :
    a * L * ((L : ℝ) - 1) ≤ Mmat a L (L - 1) R R := by
  have hdeg := degree_allRight L hL R hR
  unfold Mmat
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, if_false, smul_eq_mul, add_zero]
  have hdeg' : ((L * (L - 1) : ℕ) : ℝ) ≤ ((tokenGraph (KLL L) (L - 1)).degree R : ℝ) := by
    exact_mod_cast hdeg
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hdeg'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hdeg' ha

theorem mtilde_isHermitian (a : ℝ) (L : ℕ) : (Mtilde a L).IsHermitian := by
  unfold Mtilde
  rw [isHermitian_blockDiagonal'_iff]
  intro k
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [Mmat, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, star_trivial,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases hadj : (tokenGraph (KLL L) k).Adj i j
    · rw [if_pos hadj, if_pos hadj.symm]
    · rw [if_neg hadj, if_neg (fun h' => hadj h'.symm)]

end P2M_b7c02c38

theorem solution (a : ℝ) (ha : 4 ≤ a) (L : ℕ) (hL : 2 ≤ L) :
    a * L * ((L : ℝ) - 1) ≤ eigDesc (Mtilde a L) 0 := by
  let k : Fin L := ⟨L - 1, by omega⟩
  let R : TokV L (L - 1) := ⟨Finset.univ.map Function.Embedding.inr, by simp⟩
  have hdiag := P2M_b7c02c38.diag_le_eigDesc_zero (Mtilde a L)
    (P2M_b7c02c38.mtilde_isHermitian a L) ⟨k, R⟩
  have hentry : Mtilde a L ⟨k, R⟩ ⟨k, R⟩ = Mmat a L (L - 1) R R :=
    Matrix.blockDiagonal'_apply_eq _ _ _ _
  have hge := P2M_b7c02c38.diag_entry_ge a (by linarith) L hL R rfl
  linarith
