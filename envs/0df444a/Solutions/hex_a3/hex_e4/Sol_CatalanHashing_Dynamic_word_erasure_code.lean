-- Prove2me | solution 1 for CatalanHashing.Dynamic.word_erasure_code
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T15:21:08.787716+00:00
-- url     : https://prove2.me/submissions/850829cc-4d85-4b8d-91ce-72583790120d

import Definitions.hex_79.hex_0f.Def_CatalanHashing_Dynamic_ResidentSeed
open Polynomial

open CatalanHashing.Dynamic CatalanHashing.Dynamic.ResidentSeed

theorem solution {w s : ℕ} (hw : 0<w) (fieldSize : 2*s ≤ 2^w) :
    ∃ encode : (Fin s → Word w) → Fin (2*s) → Word w,
    ∃ decode : (Fin (2*s) → Option (Word w)) → Option (Fin s → Word w),
      ∀ (v : Fin s → Word w) (cells : Fin (2*s) → Option (Word w)),
        (∀ i a, cells i=some a → a=encode v i) →
        s ≤ (Finset.univ.filter fun i => (cells i).isSome).card →
        decode cells=some v := by
  classical
  let e := fieldWord hw
  let point (i : Fin (2*s)) := e (BitVec.ofFin (i.castLE fieldSize))
  have pinj : Function.Injective point := by
    intro i j eq
    have h := e.injective eq
    have same := congrArg (fun a : Word w => a.toNat) h
    change i.val = j.val at same
    exact Fin.ext same
  let poly (v : Fin s → Word w) := ofFn s (fun i => e (v i))
  let code (v : Fin s → Word w) (i : Fin (2*s)) := e.symm ((poly v).eval (point i))
  let fits (v : Fin s → Word w) (cells : Fin (2*s) → Option (Word w)) := ∀ i a, cells i=some a → a=code v i
  let decode (cells : Fin (2*s) → Option (Word w)) :=
    if h : ∃ v, fits v cells then some h.choose else none
  refine ⟨code,decode,?_⟩
  intro v cells good plenty
  have existsFit : ∃ z, fits z cells := ⟨v,good⟩
  simp only [decode,dif_pos existsFit,Option.some.injEq]
  let z := existsFit.choose
  change z=v
  have equalPoly : poly z=poly v := by
    by_contra neq
    have pos : 1 ≤ s := by
      by_contra! h
      have zs : s=0 := by omega
      have eq : z=v := by funext i; have := i.isLt; omega
      exact neq (congrArg poly eq)
    let positions := Finset.univ.filter fun i => (cells i).isSome
    have included : positions.image point ⊆ (poly z - poly v).roots.toFinset := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
      have agree := ((existsFit.choose_spec i a ha).symm.trans (good i a ha))
      have ev : (poly z).eval (point i)=(poly v).eval (point i) := by
        simpa [code,z] using congrArg e agree
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr neq)).mpr
        (by simp [Polynomial.IsRoot,ev]))
    have bound := (Finset.card_le_card included).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (natDegree_sub_le _ _)))
    rw [Finset.card_image_of_injective positions pinj] at bound
    have left := ofFn_natDegree_lt pos (fun i => e (z i))
    have right := ofFn_natDegree_lt pos (fun i => e (v i))
    exact (not_lt_of_ge (plenty.trans bound)) (max_lt left right)
  have coeffs := (Polynomial.injective_ofFn s) equalPoly
  exact funext fun i => e.injective (congrFun coeffs i)
