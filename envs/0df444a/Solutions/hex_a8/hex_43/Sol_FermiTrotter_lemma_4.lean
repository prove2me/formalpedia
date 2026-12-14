-- Prove2me | solution 1 for FermiTrotter.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:20.786834+00:00
-- url     : https://prove2.me/submissions/6a63ee4d-bfd9-4247-8a13-761881f8b604

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths

open scoped Matrix ComplexOrder InnerProductSpace
open FermiTrotter (Path Letter Op Vec act basisVec ann cre num)
open RealTsirelson (Fock)

variable {m : ℕ}

private def SignedBasis (v : Vec m) : Prop :=
  v = 0 ∨ ∃ (d : Fock m) (s : ℂ), (s = 1 ∨ s = -1) ∧ v = s • basisVec d

private lemma signed_smul {v : Vec m} {s : ℂ} (hs : s = 1 ∨ s = -1)
    (hv : SignedBasis v) : SignedBasis (s • v) := by
  rcases hv with rfl | ⟨d, t, ht, rfl⟩
  · exact Or.inl (smul_zero _)
  · refine Or.inr ⟨d, s * t, ?_, (mul_smul s t _).symm⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp

private lemma signed_mul {A B : Op m}
    (hA : ∀ c, SignedBasis (act A (basisVec c)))
    (hB : ∀ c, SignedBasis (act B (basisVec c))) (c : Fock m) :
    SignedBasis (act (A * B) (basisVec c)) := by
  have h : act (A * B) (basisVec c) = act A (act B (basisVec c)) := by
    simp only [act, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [h]
  rcases hB c with hz | ⟨d, s, hs, he⟩
  · rw [hz, act, map_zero]
    exact Or.inl rfl
  · rw [he, act, map_smul]
    exact signed_smul hs (hA d)

private lemma signed_column (A : Op m) (c d : Fock m)
    (h : ∀ e, A e c ≠ 0 → e = d ∧ (A e c = 1 ∨ A e c = -1)) :
    SignedBasis (act A (basisVec c)) := by
  have he : act A (basisVec c) = A d c • basisVec d := by
    ext e
    change (A *ᵥ Pi.single c (1 : ℂ)) e = _
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hed : e = d
    · simp [basisVec, hed]
    · have hz : A e c = 0 := by
        by_contra hn
        exact hed (h e hn).1
      simp [basisVec, hed, hz]
  by_cases hz : A d c = 0
  · exact Or.inl (by rw [he, hz, zero_smul])
  · exact Or.inr ⟨d, A d c, (h d hz).2, he⟩

private lemma ann_entry (j : Fin m) (x y : Fock m) (hne : ann j x y ≠ 0) :
    x = Function.update y j 0 ∧ y = Function.update x j 1 ∧
      (ann j x y = 1 ∨ ann j x y = -1) := by
  simp only [ann, RealTsirelson.annihilation, Matrix.of_apply] at hne ⊢
  split at hne
  · next h =>
      refine ⟨Function.eq_update_iff.mpr ⟨h.2.1, h.1⟩,
        Function.eq_update_iff.mpr ⟨h.2.2, fun k hk => (h.1 k hk).symm⟩, ?_⟩
      rw [if_pos h, Finset.prod_pow_eq_pow_sum]
      exact neg_one_pow_eq_or ℂ _
  · exact (hne rfl).elim

private lemma signed_ann (j : Fin m) (c : Fock m) :
    SignedBasis (act (ann j) (basisVec c)) := by
  apply signed_column _ _ (Function.update c j 0)
  intro e he
  obtain ⟨hd, _, hs⟩ := ann_entry j e c he
  exact ⟨hd, hs⟩

private lemma signed_cre (j : Fin m) (c : Fock m) :
    SignedBasis (act (cre j) (basisVec c)) := by
  apply signed_column _ _ (Function.update c j 1)
  intro e he
  simp only [cre, Matrix.conjTranspose_apply] at he ⊢
  have hn : ann j c e ≠ 0 := fun hz => he (by rw [hz, star_zero])
  obtain ⟨_, hd, hs⟩ := ann_entry j c e hn
  refine ⟨hd, ?_⟩
  rcases hs with h | h <;> simp [h]

private lemma signed_word (w : List (Letter m)) (c : Fock m) :
    SignedBasis (act (w.map Letter.op).prod (basisVec c)) := by
  induction w generalizing c with
  | nil =>
    exact Or.inr ⟨c, 1, Or.inl rfl, by simp [act, Matrix.toEuclideanLin]⟩
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons]
    refine signed_mul ?_ ih c
    cases l with
    | cr j => exact signed_cre j
    | an j => exact signed_ann j
    | num j => exact signed_mul (signed_cre j) (signed_ann j)

theorem solution (n : ℕ) (P : Path n) (c : RealTsirelson.Fock n) :
    act P.eval (basisVec c) = 0 ∨
      ∃ (c' : RealTsirelson.Fock n) (s : ℂ), (s = 1 ∨ s = -1) ∧
        act P.eval (basisVec c) = s • basisVec c' := by
  change SignedBasis (act P.eval (basisVec c))
  rw [Path.eval, act, map_smul, LinearMap.smul_apply]
  exact signed_smul (neg_one_pow_eq_or ℂ P.a.val) (signed_word P.letters c)
