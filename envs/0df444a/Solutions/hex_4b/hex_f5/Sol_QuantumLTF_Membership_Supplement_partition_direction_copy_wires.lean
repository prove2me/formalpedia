-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.partition_direction_copy_wires
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:01.667534+00:00
-- url     : https://prove2.me/submissions/58ac0caa-040a-4b1f-9a7a-fcddb5ad01de

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem solution (m k a b extra : ℕ) :
    let s := a+b
    let N := (m+k)*s
    let low (j : Fin m) (i : Fin b) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),(Fin.natAdd a i))).castAdd extra
    let high (j : Fin m) (i : Fin a) : Fin (N+extra) :=
      (finProdFinEquiv ((j.castAdd k),(i.castAdd b))).castAdd extra
    ∃ dorm : Fin (k*s) ↪ Fin (N+extra),
      (∀ j : Fin k, ∀ i : Fin s, dorm (finProdFinEquiv (j,i)) =
        (finProdFinEquiv (Fin.natAdd m j,i)).castAdd extra) ∧
      (∀ i, (dorm i).val < N) ∧
      (∀ j i, (high j i).val < N ∧ high j i ∉ Set.range dorm) ∧
      (∀ j i, low j i ∉ Set.range dorm ∧ ∀ j' i', high j' i' ≠ low j i) ∧
      ∀ p : Fin (N+extra), p.val < N →
        (∃ j i, p = high j i) ∨ (∃ j i, p = low j i) ∨ p ∈ Set.range dorm := by
  intro s N low high
  let dorm : Fin (k*s) ↪ Fin (N+extra) :=
    ⟨fun i =>
      let ji := finProdFinEquiv.symm i
      (finProdFinEquiv (Fin.natAdd m ji.1,ji.2)).castAdd extra, by
      intro i j h
      have hh := finProdFinEquiv.injective ((Fin.castAddEmb extra).injective h)
      have H1 := (Fin.natAddEmb m).injective (congrArg Prod.fst hh)
      have H2 := congrArg Prod.snd hh
      exact finProdFinEquiv.symm.injective (Prod.ext H1 H2)⟩
  have eval (j : Fin k) (i : Fin s) : dorm (finProdFinEquiv (j,i)) =
        (finProdFinEquiv (Fin.natAdd m j,i)).castAdd extra := by
    change (finProdFinEquiv (Fin.natAdd m ((finProdFinEquiv.symm (finProdFinEquiv (j,i))).1),
      (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2)).castAdd extra = _
    rw [Equiv.symm_apply_apply]
  have low_lt (j : Fin m) (i : Fin b) : (low j i).val < N := by
    exact (finProdFinEquiv (j.castAdd k,Fin.natAdd a i)).isLt
  have high_lt (j : Fin m) (i : Fin a) : (high j i).val < N := by
    exact (finProdFinEquiv (j.castAdd k,i.castAdd b)).isLt
  have dorm_lt (i : Fin (k*s)) : (dorm i).val < N := by
    obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [eval]
    exact (finProdFinEquiv (Fin.natAdd m j,l)).isLt
  have excludes (j : Fin m) (i : Fin s) :
      (finProdFinEquiv (j.castAdd k,i)).castAdd extra ∉ Set.range dorm := by
    rintro ⟨l,h⟩
    obtain ⟨⟨k',i'⟩,rfl⟩ := finProdFinEquiv.surjective l
    rw [eval] at h
    have H := congrArg (fun z : Fin (m+k) × Fin s => z.1.val) (finProdFinEquiv.injective ((Fin.castAddEmb extra).injective h))
    change m+k'.val = j.val at H
    exact (Nat.not_lt_of_ge (by omega) j.isLt)
  refine ⟨dorm,eval,dorm_lt,fun j i => ⟨high_lt j i,excludes j (i.castAdd b)⟩,
    fun j i => ⟨excludes j (Fin.natAdd a i),?_⟩,?_⟩
  · intro j' i' H
    have he := congrArg (fun z : Fin (m+k) × Fin s => z.2.val)
      (finProdFinEquiv.injective ((Fin.castAddEmb extra).injective H))
    change i'.val = a+i.val at he
    exact Nat.not_lt_of_ge (by omega) i'.isLt
  · intro p hp
    let p' : Fin N := ⟨p.val,hp⟩
    have P : p = p'.castAdd extra := Fin.ext rfl
    obtain ⟨⟨j,i⟩,hj⟩ := finProdFinEquiv.surjective p'
    rw [P,← hj]
    by_cases hj : j.val < m
    · let j' := j.castLT hj
      have Hj : j = j'.castAdd k := Fin.ext rfl
      by_cases hi : i.val < a
      · let i' := i.castLT hi
        have Hi : i = i'.castAdd b := Fin.ext rfl
        exact Or.inl ⟨j',i',by rw [Hj,Hi]⟩
      · let i' : Fin b := ⟨i.val-a,by have := i.isLt; dsimp [s] at *; omega⟩
        have Hi : i = Fin.natAdd a i' := by
          apply Fin.ext
          change i.val = a+(i.val-a)
          omega
        exact Or.inr (Or.inl ⟨j',i',by rw [Hj,Hi]⟩)
    · let j' : Fin k := ⟨j.val-m,by have := j.isLt; omega⟩
      have Hj : j = Fin.natAdd m j' := by
        apply Fin.ext
        change j.val = m+(j.val-m)
        omega
      exact Or.inr (Or.inr ⟨finProdFinEquiv (j',i),by rw [eval,Hj]⟩)
