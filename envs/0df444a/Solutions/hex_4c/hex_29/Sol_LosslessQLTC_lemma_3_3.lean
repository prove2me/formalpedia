-- Prove2me | solution 1 for LosslessQLTC.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:59:14.826437+00:00
-- url     : https://prove2.me/submissions/4e62d1d9-2ff0-440c-9379-22a5ba820529

import Mathlib
import Definitions.hex_16.hex_f3.Def_LosslessQLTC_Paths

namespace LosslessQLTC

theorem l33_card_cons {k : ℕ} (X : SquareComplex k) (y x : X.Vtx) (a : Fin k)
    (π : List (Fin k)) :
    (fiber X y (a :: π) x).card =
      ∑ z ∈ Finset.univ.filter (fun z => X.up y z ∧ X.type z = insert a (X.type y)),
        (fiber X z π x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p 1)
    (t := Finset.univ.filter (fun z => X.up y z ∧ X.type z = insert a (X.type y)))]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.card_nbij' (fun p => Fin.tail p) (fun q => Fin.cons y q) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨hp0, hpl, hps⟩, hz⟩ := hp
      refine ⟨hz, hpl, fun j => ?_⟩
      have := hps j.succ
      simpa [Fin.tail] using this
    · intro q hq
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨hq0, hql, hqs⟩ := hq
      refine ⟨⟨rfl, ?_, fun j => ?_⟩, ?_⟩
      · have : (Fin.last ((a :: π).length) : Fin ((a :: π).length + 1)) =
            (Fin.last π.length).succ := rfl
        rw [this, Fin.cons_succ]; exact hql
      · refine Fin.cases ?_ (fun j' => ?_) j
        · have e0 : (0 : Fin (a :: π).length).succ = (0 : Fin (π.length + 1)).succ := rfl
          have e1 : (0 : Fin (a :: π).length).castSucc = 0 := rfl
          rw [e0, e1, Fin.cons_succ, Fin.cons_zero, hq0]
          exact hz'
        · have e1 : (Fin.succ j' : Fin (a :: π).length).castSucc = j'.castSucc.succ := rfl
          rw [e1, Fin.cons_succ, Fin.cons_succ]
          exact hqs j'
      · exact hq0
    · intro p hp
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [← hp.1.1]; exact Fin.cons_self_tail p
    · intro q _; exact Fin.tail_cons _ _
  · intro p hp
    simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have h := hp.2.2 0
    rw [← hp.1]; exact h

/-- Middle vertices of the two-step paths `y → a → b` in directions `i` then `j`. -/
theorem l33_swap_le {k : ℕ} (X : SquareComplex k) (y b : X.Vtx) (i j : Fin k) :
    (Finset.univ.filter fun a => (X.up y a ∧ X.type a = insert i (X.type y)) ∧
        (X.up a b ∧ X.type b = insert j (X.type a))).card ≤
      (Finset.univ.filter fun a => (X.up y a ∧ X.type a = insert j (X.type y)) ∧
        (X.up a b ∧ X.type b = insert i (X.type a))).card := by
  classical
  let f : X.Vtx → X.Vtx := fun a =>
    if h : X.up y a ∧ X.up a b then (X.complete_middle h.1 h.2).exists.choose else a
  have hf : ∀ a (h : X.up y a ∧ X.up a b), X.Square b a (f a) y := by
    intro a h
    simp only [f, dif_pos h]
    exact (X.complete_middle h.1 h.2).exists.choose_spec
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨⟨hya, hta⟩, hab, htb⟩ := ha
    have hsq := hf a ⟨hya, hab⟩
    obtain ⟨-, hya', -, ha'b⟩ := X.square_up hsq
    have hne := X.square_type hsq
    obtain ⟨l, hl, ht'⟩ := X.up_type hya'
    obtain ⟨m, hm, htb'⟩ := X.up_type ha'b
    have hlb : l ∈ X.type b := by
      rw [htb', ht']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [htb, hta, Finset.mem_insert, Finset.mem_insert] at hlb
    rcases hlb with h1 | h1 | h1
    · subst h1
      refine ⟨⟨hya', ht'⟩, ha'b, ?_⟩
      rw [htb, hta, ht', Finset.insert_comm]
    · subst h1; exact absurd (hta.trans ht'.symm) hne
    · exact absurd h1 hl
  · intro a1 ha1 a2 ha2 he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha1 ha2
    have s1 := X.square_symm (hf a1 ⟨ha1.1.1, ha1.2.1⟩)
    have s2 := X.square_symm (hf a2 ⟨ha2.1.1, ha2.2.1⟩)
    rw [he] at s1
    obtain ⟨hya', -, ha'b, -⟩ := X.square_up s2
    exact (X.complete_middle hya' ha'b).unique s1 s2

theorem l33_card_two {k : ℕ} (X : SquareComplex k) (y x : X.Vtx) (i j : Fin k)
    (ρ : List (Fin k)) :
    (fiber X y (i :: j :: ρ) x).card =
      ∑ b, (Finset.univ.filter fun a => (X.up y a ∧ X.type a = insert i (X.type y)) ∧
        (X.up a b ∧ X.type b = insert j (X.type a))).card * (fiber X b ρ x).card := by
  rw [l33_card_cons]
  simp_rw [l33_card_cons, Finset.sum_filter, Finset.card_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h2 : X.up a b ∧ X.type b = insert j (X.type a) <;> simp [h, h2]
  · symm; refine Finset.sum_eq_zero fun b _ => ?_
    simp [h]

theorem l33_swap {k : ℕ} (X : SquareComplex k) (y x : X.Vtx) (i j : Fin k)
    (ρ : List (Fin k)) :
    (fiber X y (i :: j :: ρ) x).card = (fiber X y (j :: i :: ρ) x).card := by
  rw [l33_card_two, l33_card_two]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [le_antisymm (l33_swap_le X y b i j) (l33_swap_le X y b j i)]

theorem l33_perm {k : ℕ} (X : SquareComplex k) (x : X.Vtx) {π π' : List (Fin k)}
    (h : π.Perm π') : ∀ y, (fiber X y π x).card = (fiber X y π' x).card := by
  induction h with
  | nil => intro y; rfl
  | cons a _ ih =>
    intro y
    rw [l33_card_cons, l33_card_cons]
    exact Finset.sum_congr rfl fun z _ => ih z
  | swap a b ρ => intro y; exact l33_swap X y x b a ρ
  | trans _ _ ih1 ih2 => intro y; exact (ih1 y).trans (ih2 y)

end LosslessQLTC

theorem solution {k : ℕ} (X : LosslessQLTC.SquareComplex k) (v : X.Vtx) (hv : X.type v = ∅)
    (I : Finset (Fin k)) (x : X.Vtx) (hx : x ∈ LosslessQLTC.LkType X v I) (π π' : List (Fin k))
    (hπ : LosslessQLTC.IsOrdering π I) (hπ' : LosslessQLTC.IsOrdering π' I) :
    (LosslessQLTC.fiber X v π x).card = (LosslessQLTC.fiber X v π' x).card :=
  LosslessQLTC.l33_perm X x
    (List.perm_of_nodup_nodup_toFinset_eq hπ.1 hπ'.1 (hπ.2.trans hπ'.2.symm)) v
