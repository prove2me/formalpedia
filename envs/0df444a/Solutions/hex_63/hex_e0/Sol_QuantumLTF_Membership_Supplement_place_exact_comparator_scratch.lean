-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.place_exact_comparator_scratch
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:19:57.787697+00:00
-- url     : https://prove2.me/submissions/85f57086-cc94-46c4-a704-fbbc7d3b179c

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution (main p a total : ℕ) (place : Fin (main+p+a+2) ↪ Fin total) :
    ∃ (post : Fin main ↪ Fin total) (work : Fin p ↪ Fin total)
      (anc : Fin a ↪ Fin total) (one temp : Fin total),
      (∀ i, post i ∈ Set.range place) ∧ (∀ i, work i ∈ Set.range place) ∧
      (∀ i, anc i ∈ Set.range place) ∧ one ∈ Set.range place ∧ temp ∈ Set.range place ∧
      (∀ i, work i ∉ Set.range post) ∧ (∀ i, anc i ∉ Set.range post) ∧
      one ∉ Set.range post ∧ temp ∉ Set.range post ∧
      (∀ i j, work i ≠ anc j) ∧ one ∉ Set.range work ∧ temp ∉ Set.range work ∧
      (∀ j, temp ≠ anc j) ∧ (∀ j, one ≠ anc j) ∧ one ≠ temp ∧
      ∀ i, post i = place (((i.castAdd p).castAdd a).castAdd 2) := by
  let post (i : Fin main) : Fin (main+p+a+2) := ((i.castAdd p).castAdd a).castAdd 2
  let work (i : Fin p) : Fin (main+p+a+2) := ((Fin.natAdd main i).castAdd a).castAdd 2
  let anc (i : Fin a) : Fin (main+p+a+2) := (Fin.natAdd (main+p) i).castAdd 2
  let one : Fin (main+p+a+2) := Fin.natAdd (main+p+a) 0
  let temp : Fin (main+p+a+2) := Fin.natAdd (main+p+a) 1
  let mkEmb {n : ℕ} (f : Fin n → Fin (main+p+a+2)) (off : ℕ)
      (hf : ∀ i, (f i).val = off+i.val) : Fin n ↪ Fin total :=
    ⟨fun i => place (f i), by
      intro i j h
      have E := congrArg Fin.val (place.injective h)
      rw [hf,hf] at E
      exact Fin.ext (by omega)⟩
  let post' := mkEmb post 0 (by intro i; change i.val = 0+i.val; omega)
  let work' := mkEmb work main (by intro i; rfl)
  let anc' := mkEmb anc (main+p) (by intro i; rfl)
  have outs {i j : Fin (main+p+a+2)} (h : place i = place j) : i.val = j.val :=
    congrArg Fin.val (place.injective h)
  refine ⟨post',work',anc',place one,place temp,fun i => ⟨post i,rfl⟩,fun i => ⟨work i,rfl⟩,
    fun i => ⟨anc i,rfl⟩,⟨one,rfl⟩,⟨temp,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ => rfl⟩
  · intro i
    rintro ⟨j,h⟩
    have H := outs h
    change j.val = main+i.val at H
    exact (Nat.not_lt_of_ge (by omega) j.isLt)
  · intro i
    rintro ⟨j,h⟩
    have H := outs h
    change j.val = main+p+i.val at H
    exact (Nat.not_lt_of_ge (by omega) j.isLt)
  · rintro ⟨j,h⟩
    have H := outs h
    change j.val = main+p+a+0 at H
    exact (Nat.not_lt_of_ge (by omega) j.isLt)
  · rintro ⟨j,h⟩
    have H := outs h
    change j.val = main+p+a+1 at H
    exact (Nat.not_lt_of_ge (by omega) j.isLt)
  · intro i j h
    have H := outs h
    change main+i.val = main+p+j.val at H
    exact (Nat.not_lt_of_ge (by omega) i.isLt)
  · rintro ⟨i,h⟩
    have H := outs h
    change main+i.val = main+p+a+0 at H
    exact (Nat.not_lt_of_ge (by omega) i.isLt)
  · rintro ⟨i,h⟩
    have H := outs h
    change main+i.val = main+p+a+1 at H
    exact (Nat.not_lt_of_ge (by omega) i.isLt)
  · intro i h
    have H := outs h
    change main+p+a+1 = main+p+i.val at H
    exact (Nat.not_lt_of_ge (by omega) i.isLt)
  · intro i h
    have H := outs h
    change main+p+a+0 = main+p+i.val at H
    exact (Nat.not_lt_of_ge (by omega) i.isLt)
  · intro h
    have H := outs h
    change main+p+a+0 = main+p+a+1 at H
    omega
