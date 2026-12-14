-- Prove2me | solution 1 for HaagEntropic.eq_19
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:03:30.097924+00:00
-- url     : https://prove2.me/submissions/5a401903-55e2-47da-b3fb-60d57837636a

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain

open HaagEntropic

namespace P2M_75e6df25

theorem sum_eigenvalues_eq_roots {k : Type*} {fk : Fintype k} {ik : DecidableEq k}
    {C : Matrix k k ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hC.eigenvalues i) = ((C.charpoly.roots.map RCLike.re).map f).sum := by
  rw [hC.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re]
  rfl

theorem matrixEntropy_submatrix {m n : Type*} {fm : Fintype m} {fn : Fintype n}
    {im : DecidableEq m} {inn : DecidableEq n} (A : Matrix n n ℂ) (e : m ≃ n) :
    @matrixEntropy m fm im (A.submatrix e e) = @matrixEntropy n fn inn A := by
  unfold matrixEntropy
  by_cases hA : A.IsHermitian
  · have hB : (A.submatrix e e).IsHermitian := hA.submatrix e
    rw [dif_pos hB, dif_pos hA, sum_eigenvalues_eq_roots hB, sum_eigenvalues_eq_roots hA]
    have := Matrix.charpoly_reindex e.symm A
    simp only [Matrix.reindex_apply, Equiv.symm_symm] at this
    rw [this]
  · have hB : ¬ (A.submatrix e e).IsHermitian := by rwa [Matrix.isHermitian_submatrix_equiv]
    rw [dif_neg hB, dif_neg hA]

theorem mem_shiftSet_iff (j : ℤ) (S : Finset ℤ) (y : ℤ) : y ∈ shiftSet j S ↔ y - j ∈ S := by
  simp only [shiftSet, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨y - j, h, by ring⟩

theorem pullConfig_bijective {d : ℕ} (j : ℤ) (S : Finset ℤ) :
    Function.Bijective (pullConfig (d := d) j S) := by
  constructor
  · intro σ σ' h
    funext y
    obtain ⟨y, hy⟩ := y
    have hy' : y - j ∈ S := (mem_shiftSet_iff j S y).1 hy
    have := congrFun h ⟨y - j, hy'⟩
    simp only [pullConfig, Equiv.coe_toEmbedding, Equiv.coe_addRight] at this
    have e : (⟨y - j + j, Finset.mem_map_of_mem _ hy'⟩ : shiftSet j S) = ⟨y, hy⟩ :=
      Subtype.ext (sub_add_cancel y j)
    rwa [e] at this
  · intro ρ
    refine ⟨fun y => ρ ⟨y.1 - j, (mem_shiftSet_iff j S y.1).1 y.2⟩, ?_⟩
    funext x
    simp only [pullConfig, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    congr 1
    ext
    simp

noncomputable def pullEquiv {d : ℕ} (j : ℤ) (S : Finset ℤ) :
    (shiftSet j S → Fin d) ≃ (S → Fin d) :=
  Equiv.ofBijective _ (pullConfig_bijective j S)

theorem pullEquiv_apply {d : ℕ} (j : ℤ) (S : Finset ℤ) (σ : shiftSet j S → Fin d) :
    pullEquiv j S σ = pullConfig j S σ := rfl

theorem densityMatrix_shift1 {d : ℕ} (ω : QLState ℤ d) (hti : IsTranslationInvariant ω)
    (S : Finset ℤ) :
    densityMatrix ω (shiftSet 1 S) =
      (densityMatrix ω S).submatrix (pullEquiv 1 S) (pullEquiv 1 S) := by
  ext σ τ
  simp only [Matrix.submatrix_apply, pullEquiv_apply, densityMatrix]
  rw [← hti S]
  congr 1
  ext σ' τ'
  have hinj := (pullConfig_bijective (d := d) 1 S).1
  simp only [shiftAlg, Matrix.single_apply, hinj.eq_iff]

theorem localEntropy_shift1 {d : ℕ} (ω : QLState ℤ d) (hti : IsTranslationInvariant ω)
    (S : Finset ℤ) : localEntropy ω (shiftSet 1 S) = localEntropy ω S := by
  unfold localEntropy
  rw [densityMatrix_shift1 ω hti S]
  exact matrixEntropy_submatrix _ _

theorem shiftSet_zero (S : Finset ℤ) : shiftSet 0 S = S := by
  ext x
  simp only [shiftSet, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight, add_zero,
    exists_eq_right]

theorem shiftSet_shiftSet (a b : ℤ) (S : Finset ℤ) :
    shiftSet a (shiftSet b S) = shiftSet (b + a) S := by
  ext x
  rw [mem_shiftSet_iff, mem_shiftSet_iff, mem_shiftSet_iff]
  constructor <;> intro h <;> convert h using 1 <;> ring

theorem localEntropy_shift {d : ℕ} (ω : QLState ℤ d) (hti : IsTranslationInvariant ω)
    (j : ℤ) (S : Finset ℤ) : localEntropy ω (shiftSet j S) = localEntropy ω S := by
  induction j using Int.induction_on with
  | zero => rw [shiftSet_zero]
  | succ i ih =>
    rw [← shiftSet_shiftSet, localEntropy_shift1 ω hti, ih]
  | pred i ih =>
    rw [← ih, ← localEntropy_shift1 ω hti (shiftSet (-(i : ℤ) - 1) S), shiftSet_shiftSet]
    congr 2
    ring

end P2M_75e6df25

open P2M_75e6df25 in
theorem solution {d : ℕ} (ω : QLState ℤ d) (hpure : ω.IsPure) (hti : IsTranslationInvariant ω)
    (m n : ℕ) (hmn : m ≤ n) :
    cmiChain ω m n =
        localEntropy ω (Finset.Ioc (-(n : ℤ)) m) - localEntropy ω (Finset.Ioc (-(n : ℤ)) (-(m : ℤ)))
          + localEntropy ω (Finset.Ioc (-(m : ℤ)) n) - localEntropy ω (Finset.Ioc (m : ℤ) n) ∧
      cmiChain ω m n = 2 * (chainEntropy ω (n + m) - chainEntropy ω (n - m)) := by
  have h1 : Finset.Ioc (-(m : ℤ)) m ∪ Finset.Ioc (-(n : ℤ)) (-(m : ℤ)) =
      Finset.Ioc (-(n : ℤ)) m := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have h2 : Finset.Ioc (-(m : ℤ)) m ∪ Finset.Ioc (m : ℤ) n = Finset.Ioc (-(m : ℤ)) n := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hc : cmiChain ω m n =
      localEntropy ω (Finset.Ioc (-(n : ℤ)) m) - localEntropy ω (Finset.Ioc (-(n : ℤ)) (-(m : ℤ)))
          + localEntropy ω (Finset.Ioc (-(m : ℤ)) n) - localEntropy ω (Finset.Ioc (m : ℤ) n) := by
    unfold cmiChain
    rw [h1, h2]
    ring
  refine ⟨hc, ?_⟩
  have e1 : Finset.Ioc (-(n : ℤ)) m = shiftSet (1 - n) (Finset.Ico (0 : ℤ) ((n + m : ℕ) : ℤ)) := by
    ext x
    rw [mem_shiftSet_iff, Finset.mem_Ioc, Finset.mem_Ico]
    push_cast
    omega
  have e2 : Finset.Ioc (-(m : ℤ)) n = shiftSet (1 - m) (Finset.Ico (0 : ℤ) ((n + m : ℕ) : ℤ)) := by
    ext x
    rw [mem_shiftSet_iff, Finset.mem_Ioc, Finset.mem_Ico]
    push_cast
    omega
  have e3 : Finset.Ioc (-(n : ℤ)) (-(m : ℤ)) =
      shiftSet (1 - n) (Finset.Ico (0 : ℤ) ((n - m : ℕ) : ℤ)) := by
    ext x
    rw [mem_shiftSet_iff, Finset.mem_Ioc, Finset.mem_Ico, Nat.cast_sub hmn]
    omega
  have e4 : Finset.Ioc (m : ℤ) n = shiftSet (m + 1) (Finset.Ico (0 : ℤ) ((n - m : ℕ) : ℤ)) := by
    ext x
    rw [mem_shiftSet_iff, Finset.mem_Ioc, Finset.mem_Ico, Nat.cast_sub hmn]
    omega
  rw [hc, e1, e2, e3, e4, localEntropy_shift ω hti, localEntropy_shift ω hti,
    localEntropy_shift ω hti, localEntropy_shift ω hti]
  unfold chainEntropy
  ring

