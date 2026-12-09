-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.pack_disjoint_qubit_registers
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:06.700501+00:00
-- url     : https://prove2.me/submissions/f520bda6-0285-48cd-959f-c110d180f903

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem solution {I : Type*} (n : I → ℕ) {m : ℕ} (e : ∀ i, Fin (n i) ↪ Fin m)
    (disj : ∀ i j, i ≠ j → ∀ t, e i t ∉ Set.range (e j)) :
    ∃ pack : (∀ i, Qubits (n i)) → Qubits m,
      (∀ x i, pack x ∘ e i = x i) ∧
      (∀ x w, (∀ i, w ∉ Set.range (e i)) → pack x w = false) ∧
      ∀ y : Qubits m, (∀ w, (∀ i, w ∉ Set.range (e i)) → y w = false) →
        pack (fun i => y ∘ e i) = y := by
  classical
  let source (w : Fin m) (h : ∃ t : Σ i, Fin (n i), e t.1 t.2 = w) : Σ i, Fin (n i) :=
    Classical.choose h
  have location (w : Fin m) (h : ∃ t : Σ i, Fin (n i), e t.1 t.2 = w) :
      e (source w h).1 (source w h).2 = w := Classical.choose_spec h
  have unique {a b : Σ i, Fin (n i)} (h : e a.1 a.2 = e b.1 b.2) : a=b := by
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    have H : i=j := by
      by_contra hn
      exact disj i j hn u ⟨v,h.symm⟩
    subst j
    have hv : u=v := (e i).injective h
    subst v
    rfl
  let pack (x : ∀ i, Qubits (n i)) (w : Fin m) :=
    if h : ∃ t : Σ i, Fin (n i), e t.1 t.2 = w then x (source w h).1 (source w h).2 else false
  have hP (x : ∀ i, Qubits (n i)) (i : I) (t : Fin (n i)) : pack x (e i t) = x i t := by
    have H : ∃ t' : Σ i, Fin (n i), e t'.1 t'.2 = e i t := ⟨⟨i,t⟩,rfl⟩
    have hs : source (e i t) H = ⟨i,t⟩ := unique (location _ H)
    change (if h : ∃ t' : Σ i, Fin (n i), e t'.1 t'.2 = e i t then
      x (source _ h).1 (source _ h).2 else false) = _
    rw [dif_pos H]
    exact congrArg (fun z : Σ i, Fin (n i) => x z.1 z.2) hs
  have hZ (x : ∀ i, Qubits (n i)) (w : Fin m) (hw : ∀ i, w ∉ Set.range (e i)) :
      pack x w = false := by
    have H : ¬∃ t : Σ i, Fin (n i), e t.1 t.2 = w := by
      rintro ⟨⟨i,t⟩,h⟩
      exact hw i ⟨_,h⟩
    simp only [pack,dif_neg H]
  refine ⟨pack,fun x i => funext (hP x i),hZ,?_⟩
  intro y hy
  funext w
  by_cases h : ∃ t : Σ i, Fin (n i), e t.1 t.2 = w
  · obtain ⟨⟨i,t⟩,rfl⟩ := h
    exact hP (fun i => y ∘ e i) i t
  · have H : ∀ i, w ∉ Set.range (e i) := fun i ⟨v,e'⟩ => h ⟨⟨i,v⟩,e'⟩
    exact (hZ (fun i => y ∘ e i) w H).trans (hy w H).symm
