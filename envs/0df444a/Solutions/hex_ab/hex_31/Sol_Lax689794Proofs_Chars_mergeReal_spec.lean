-- Prove2me | solution 1 for Lax689794Proofs.Chars.mergeReal_spec
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:08:45.106156+00:00
-- url     : https://prove2.me/submissions/f023e991-be07-4118-ac4d-1deedd675c0c

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Trees.Bridge1Rt
section SourceModule1

/-!
# Basic facts about `RT`

Induction principle, membership characterisations of `verts`/`bags`, and unfolding of `Conn`.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
theorem ind_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) : ∀ t, P t
  | .node b ks => h b ks (indL_rec h ks)
theorem indL_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) :
    ∀ ks : List RT, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ ind_rec h k'
    · exact indL_rec h ks k hk
end

theorem ind_pair : (type_of% @ind_rec) ∧ (type_of% @indL_rec) :=
  ⟨@ind_rec, @indL_rec⟩

/-- Induction principle for `RT` (nested through `List`). -/
theorem ind : type_of% @ind_rec := ind_pair.1

mutual
theorem mem_verts_iff : ∀ (t : RT) (x : ℕ), x ∈ t.verts ↔ ∃ X ∈ t.bags, x ∈ X
  | .node b ks, x => by
    simp only [verts, bags, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
    simp only [mem_bagsL_iff ks]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl h
      · obtain ⟨X, hX, hx⟩ := (mem_verts_iff k x).1 h
        exact Or.inr ⟨X, ⟨k, hk, hX⟩, hx⟩
    · rintro (h | ⟨X, ⟨k, hk, hX⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, (mem_verts_iff k x).2 ⟨X, hX, hx⟩⟩
theorem mem_vertsL_iff : ∀ (ks : List RT) (x : ℕ), x ∈ vertsL ks ↔ ∃ k ∈ ks, x ∈ k.verts
  | [], x => by simp [vertsL]
  | k :: ks, x => by
    simp only [vertsL, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
theorem mem_bagsL_iff : ∀ (ks : List RT) (X : Finset ℕ), X ∈ bagsL ks ↔ ∃ k ∈ ks, X ∈ k.bags
  | [], X => by simp [bagsL]
  | k :: ks, X => by
    simp only [bagsL, List.mem_append, List.mem_cons, exists_eq_or_imp]
    rw [mem_bagsL_iff ks X]
end

mutual
theorem connL_iff : ∀ ks : List RT, ConnL ks ↔ ∀ k ∈ ks, Conn k
  | [] => by simp [ConnL]
  | k :: ks => by
    simp only [ConnL, List.mem_cons, forall_eq_or_imp]
    rw [connL_iff ks]
end

theorem conn_node_iff (b : Finset ℕ) (ks : List RT) :
    Conn (.node b ks) ↔ (∀ k ∈ ks, Conn k) ∧ (∀ k ∈ ks, ∀ v ∈ b, v ∈ verts k → v ∈ rootBag k) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ b) := by
  rw [Conn, connL_iff]

theorem verts_node {x : ℕ} (b : Finset ℕ) (ks : List RT) :
    x ∈ verts (.node b ks) ↔ x ∈ b ∨ ∃ k ∈ ks, x ∈ verts k := by
  simp only [verts, Finset.mem_union, mem_vertsL_iff]

theorem bags_node {X : Finset ℕ} (b : Finset ℕ) (ks : List RT) :
    X ∈ bags (.node b ks) ↔ X = b ∨ ∃ k ∈ ks, X ∈ bags k := by
  simp only [bags, List.mem_cons, mem_bagsL_iff]

end RT

end Lax689794Proofs.Trees

end SourceModule1

-- Lax689794Proofs.Seq.Stack
section SourceModule3

/-! ### `Lax689794Proofs.Seq.Basic` -/

section

/-!
# Typical sequences (Bodlaender–Kloks, §3): the two reduction operations

Integer sequences are `List ℕ`.  This file defines the two operations of Def. 3.5
(remove a consecutive repetition; the *typical operation*) as one reduction step `Red`,
its reflexive-transitive closure `Reach`, the normal forms `NF` ("no operation possible
any more"), and an index view (`Dup`, `Win`) of the same notions.
-/

namespace Lax689794Proofs.Seq

theorem InR.left (x y : ℕ) : InR x x y := by unfold InR; omega

theorem InR.right (x y : ℕ) : InR y x y := by unfold InR; omega

theorem InR.self_iff {z x : ℕ} : InR z x x ↔ z = x := by unfold InR; omega

/-- Iterating the operations. -/
abbrev Reach : List ℕ → List ℕ → Prop := Relation.ReflTransGen Red

theorem Red.length_lt {a b : List ℕ} (h : Red a b) : b.length < a.length := by
  cases h with
  | dup l x r => simp
  | typ l x m y r hm _ =>
    have : 0 < m.length := List.length_pos_iff.mpr hm
    simp; omega

theorem Red.sublist {a b : List ℕ} (h : Red a b) : b.Sublist a := by
  cases h with
  | dup l x r =>
    apply List.Sublist.append_left
    exact (List.Sublist.cons _ (List.Sublist.refl _))
  | typ l x m y r hm _ =>
    apply List.Sublist.append_left
    exact List.Sublist.cons_cons x (List.sublist_append_right _ _)

theorem Reach.sublist {a b : List ℕ} (h : Reach a b) : b.Sublist a := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ hr ih => exact hr.sublist.trans ih

theorem Red.append_left (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (c ++ a) (c ++ b) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup (c ++ l) x r
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ (c ++ l) x m y r hm hz

theorem Red.append_right (c : List ℕ) {a b : List ℕ} (h : Red a b) : Red (a ++ c) (b ++ c) := by
  cases h with
  | dup l x r => simpa [List.append_assoc] using Red.dup l x (r ++ c)
  | typ l x m y r hm hz => simpa [List.append_assoc] using Red.typ l x m y (r ++ c) hm hz

theorem Reach.append_left (c : List ℕ) {a b : List ℕ} (h : Reach a b) : Reach (c ++ a) (c ++ b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.append_left c)

theorem NF.append_left {a b : List ℕ} (h : NF (a ++ b)) : NF a := fun _ hc =>
  h _ (hc.append_right b)

theorem nf_nil : NF [] := by
  intro b h; have := h.length_lt; simp at this

theorem exists_nf_aux : ∀ (n : ℕ) (a : List ℕ), a.length = n → ∃ b, Reach a b ∧ NF b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn
    by_cases h : NF a
    · exact ⟨a, Relation.ReflTransGen.refl, h⟩
    · simp only [NF, not_forall, not_not] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨b, hb, hnf⟩ := ih c.length (hn ▸ hc.length_lt) c rfl
      exact ⟨b, Relation.ReflTransGen.head hc hb, hnf⟩

/-- Some normal form is reachable (the operations terminate). -/
theorem exists_nf (a : List ℕ) : ∃ b, Reach a b ∧ NF b := exists_nf_aux _ a rfl

/-! ### The index view -/

/-- Entry `i` of `a` (`0` outside the range). -/
def ent (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0

theorem ent_append_left {a : List ℕ} (b : List ℕ) {i : ℕ} (h : i < a.length) :
    ent (a ++ b) i = ent a i := by
  unfold ent; exact List.getD_append _ _ _ _ h

theorem ent_append_right (a : List ℕ) {b : List ℕ} {i : ℕ} (h : a.length ≤ i) :
    ent (a ++ b) i = ent b (i - a.length) := by
  unfold ent; exact List.getD_append_right _ _ _ _ h

@[simp] theorem ent_cons_zero (x : ℕ) (a : List ℕ) : ent (x :: a) 0 = x := by
  simp [ent]

@[simp] theorem ent_cons_succ (x : ℕ) (a : List ℕ) (i : ℕ) : ent (x :: a) (i + 1) = ent a i := by
  simp [ent]

theorem ent_eq_getElem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i = a[i] := by
  unfold ent; exact List.getD_eq_getElem _ _ h

theorem ent_mem {a : List ℕ} {i : ℕ} (h : i < a.length) : ent a i ∈ a := by
  rw [ent_eq_getElem h]; exact List.getElem_mem h

/-- A repetition at index `k`. -/
def Dup (a : List ℕ) (k : ℕ) : Prop := k + 1 < a.length ∧ ent a k = ent a (k + 1)

/-- A window: indices `k < j` with `j - k ≥ 2` whose interior lies between the endpoints. -/
def Win (a : List ℕ) (k j : ℕ) : Prop :=
  k + 2 ≤ j ∧ j < a.length ∧ ∀ m, k < m → m < j → InR (ent a m) (ent a k) (ent a j)

theorem red_witness {a b : List ℕ} (h : Red a b) : (∃ k, Dup a k) ∨ ∃ k j, Win a k j := by
  cases h with
  | dup l x r =>
    left; refine ⟨l.length, ?_, ?_⟩
    · simp
    · rw [ent_append_right _ (Nat.le_refl _), ent_append_right _ (by omega)]; simp
  | typ l x m y r hm hz =>
    right
    have hmpos : 0 < m.length := List.length_pos_iff.mpr hm
    refine ⟨l.length, l.length + m.length + 1, by omega, by simp; omega, ?_⟩
    intro q hq1 hq2
    have e1 : ent (l ++ x :: (m ++ y :: r)) l.length = x := by
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e2 : ent (l ++ x :: (m ++ y :: r)) (l.length + m.length + 1) = y := by
      rw [ent_append_right _ (by omega)]
      have : l.length + m.length + 1 - l.length = m.length + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_right _ (Nat.le_refl _)]; simp
    have e3 : ent (l ++ x :: (m ++ y :: r)) q = ent m (q - l.length - 1) := by
      rw [ent_append_right _ (by omega)]
      have : q - l.length = (q - l.length - 1) + 1 := by omega
      rw [this]; simp only [ent_cons_succ]
      rw [ent_append_left _ (by omega)]; simp
    rw [e1, e2, e3]
    exact hz _ (ent_mem (by omega))

theorem exists_red_of_dup {a : List ℕ} {k : ℕ} (h : Dup a k) : ∃ b, Red a b := by
  obtain ⟨hk, he⟩ := h
  rw [ent_eq_getElem (by omega), ent_eq_getElem hk] at he
  have h1 : a = a.take k ++ a[k] :: a[k] :: a.drop (k + 1 + 1) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), ← he]
  have := Red.dup (a.take k) a[k] (a.drop (k + 1 + 1))
  rw [← h1] at this
  exact ⟨_, this⟩

theorem exists_red_of_win {a : List ℕ} {k j : ℕ} (h : Win a k j) : ∃ b, Red a b := by
  obtain ⟨hkj, hj, hz⟩ := h
  set m := (a.drop (k + 1)).take (j - k - 1) with hm
  have hmlen : m.length = j - k - 1 := by
    rw [hm]; simp; omega
  have hdrop : a.drop (k + 1) = m ++ a.drop j := by
    rw [hm]
    conv_lhs => rw [← List.take_append_drop (j - k - 1) (a.drop (k + 1))]
    rw [List.drop_drop]
    congr 2; omega
  have h1 : a = a.take k ++ ent a k :: (m ++ ent a j :: a.drop (j + 1)) := by
    calc a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons (by omega), hdrop, ent_eq_getElem (by omega),
          List.drop_eq_getElem_cons hj, ent_eq_getElem hj]
  have hm0 : m ≠ [] := by
    intro h0; rw [h0] at hmlen; simp at hmlen; omega
  have hmz : ∀ z ∈ m, InR z (ent a k) (ent a j) := by
    intro z hz'
    rw [hm] at hz'
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz'
    have hu' : u < j - k - 1 := by simp at hu; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [← ent_eq_getElem (by omega)]
    exact hz _ (by omega) (by omega)
  have := Red.typ (a.take k) (ent a k) m (ent a j) (a.drop (j + 1)) hm0 hmz
  rw [← h1] at this
  exact ⟨_, this⟩

theorem nf_iff {a : List ℕ} : NF a ↔ (∀ k, ¬ Dup a k) ∧ ∀ k j, ¬ Win a k j := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
    · obtain ⟨b, hb⟩ := exists_red_of_dup hk; exact h b hb
    · obtain ⟨b, hb⟩ := exists_red_of_win hw; exact h b hb
  · rintro ⟨h1, h2⟩ b hb
    rcases red_witness hb with ⟨k, hk⟩ | ⟨k, j, hw⟩
    · exact h1 k hk
    · exact h2 k j hw

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Stack` -/

section

/-!
# The stack algorithm computing the typical sequence

`typical a` is a left fold of `push` over `a`; the intermediate state is always a normal
form.  `push t y` cuts the stack back to the *leftmost* index `i` whose entry `t_i` "sees"
the rest of the stack `t_{i+1}, …` inside the interval spanned by `t_i` and the new entry `y`,
and then appends `y`.
-/

namespace Lax689794Proofs.Seq

/-- Index `i` is a *candidate* for the new entry `y`: everything above it lies between `t_i` and
`y`. -/
def Cand (t : List ℕ) (i y : ℕ) : Prop :=
  ∀ k, i < k → k < t.length → InR (ent t k) (ent t i) y

theorem cand_cons_zero {x : ℕ} {t : List ℕ} {y : ℕ} :
    Cand (x :: t) 0 y ↔ ∀ z ∈ t, InR z x y := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hz
    have := h (u + 1) (by omega) (by simp; omega)
    rw [← ent_eq_getElem hu]; simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ, ent_cons_zero]
    exact h _ (ent_mem (by simp at hk'; omega))

theorem cand_cons_succ {x : ℕ} {t : List ℕ} {i y : ℕ} :
    Cand (x :: t) (i + 1) y ↔ Cand t i y := by
  constructor
  · intro h k hk hk'
    have := h (k + 1) (by omega) (by simp; omega)
    simpa using this
  · intro h k hk hk'
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ent_cons_succ]
    exact h _ (by omega) (by simp at hk'; omega)

theorem cut_spec {t : List ℕ} {y : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) :
    ∃ i, i < t.length ∧ Cand t i y ∧ (∀ i' < i, ¬ Cand t i' y) ∧ cut t y = t.take (i + 1) := by
  induction t with
  | nil => exact absurd rfl h0
  | cons x t0 ih =>
    by_cases h : ∀ z ∈ t0, InR z x y
    · have hc : cut (x :: t0) y = [x] := by
        rw [cut, if_pos h, if_neg]
        rintro ⟨h1, h2⟩; subst h1; subst h2; exact hy rfl
      exact ⟨0, by simp, cand_cons_zero.mpr h, fun i' hi' => absurd hi' (by omega), by simp [hc]⟩
    · have hc : cut (x :: t0) y = x :: cut t0 y := by rw [cut, if_neg h]
      have ht0 : t0 ≠ [] := by
        rintro rfl; exact h (by simp)
      have ht0y : t0 ≠ [y] := by
        rintro rfl; exact h (by simp [InR.right])
      obtain ⟨i, hi, hci, hli, hcut⟩ := ih ht0 ht0y
      refine ⟨i + 1, by simp; omega, cand_cons_succ.mpr hci, ?_, ?_⟩
      · intro i' hi'
        cases i' with
        | zero => exact fun hc0 => h (cand_cons_zero.mp hc0)
        | succ i'' => exact fun hc' => hli i'' (by omega) (cand_cons_succ.mp hc')
      · rw [hc, hcut]; simp

theorem push_eq {t : List ℕ} {y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y]) (hi : i < t.length)
    (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y) : push t y = t.take (i + 1) ++ [y] := by
  obtain ⟨i0, hi0, hc0, hl0, hcut⟩ := cut_spec h0 hy
  have : i = i0 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hl0 i hlt hc
    · exact hl i0 hgt hc0
  subst this
  simp [push, hcut]

theorem push_nil (y : ℕ) : push [] y = [y] := by simp [push, cut]

theorem push_single_self (y : ℕ) : push [y] y = [y] := by simp [push, cut]

theorem push_ne_nil (t : List ℕ) (y : ℕ) : push t y ≠ [] := by simp [push]

theorem push_getLast (t : List ℕ) (y : ℕ) : (push t y).getLast? = some y := by simp [push]

theorem nf_singleton (x : ℕ) : NF [x] := by
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hw => ?_⟩
  · have := hk.1; simp at this
  · have := hw.2.1; have := hw.1; simp at *; omega

/-! ### Entries of `t.take (i+1) ++ [y]` -/

theorem ent_take {t : List ℕ} {n m : ℕ} (h : m < n) : ent (t.take n) m = ent t m := by
  unfold ent
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem ent_top {t : List ℕ} {i y m : ℕ} (hi : i < t.length) (hm : m ≤ i) :
    ent (t.take (i + 1) ++ [y]) m = ent t m := by
  rw [ent_append_left _ (by simp; omega), ent_take (by omega)]

theorem ent_top_new {t : List ℕ} {i y : ℕ} (hi : i < t.length) :
    ent (t.take (i + 1) ++ [y]) (i + 1) = y := by
  have hl : (t.take (i + 1)).length = i + 1 := by simp; omega
  rw [ent_append_right _ (by omega), hl]
  simp

/-! ### `push` preserves normal forms -/

theorem nf_push {t : List ℕ} (ht : NF t) (y : ℕ) : NF (push t y) := by
  by_cases h0 : t = []
  · subst h0; rw [push_nil]; exact nf_singleton y
  by_cases hy : t = [y]
  · subst hy; rw [push_single_self]; exact nf_singleton y
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hp : push t y = t.take (i + 1) ++ [y] := by simp [push, hcut]
  rw [hp]
  have ht' := nf_iff.mp ht
  obtain ⟨hd, hw⟩ := ht'
  have hlen : (t.take (i + 1) ++ [y]).length = i + 2 := by simp; omega
  have e1 : ∀ m ≤ i, ent (t.take (i + 1) ++ [y]) m = ent t m := fun m hm => ent_top hi hm
  have e2 : ent (t.take (i + 1) ++ [y]) (i + 1) = y := ent_top_new hi
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨hk1, hk2⟩ := hk
    rw [hlen] at hk1
    by_cases hki : k + 1 ≤ i
    · rw [e1 k (by omega), e1 (k + 1) hki] at hk2
      exact hd k ⟨by omega, hk2⟩
    · have hk : k = i := by omega
      subst hk
      rw [e1 k le_rfl, e2] at hk2
      by_cases hlt : k + 1 < t.length
      · have := hc (k + 1) (by omega) hlt
        rw [hk2] at this
        have := InR.self_iff.mp this
        exact hd k ⟨hlt, by rw [hk2, this]⟩
      · have hlen1 : t.length = k + 1 := by omega
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
          simp at hk2; exact hy (by rw [hk2])
        · apply hl (k - 1) (by omega)
          intro m hm1 hm2
          have : m = k := by omega
          subst this
          rw [hk2]; exact InR.right _ _
  · obtain ⟨hk1, hj, hwin⟩ := hwin
    rw [hlen] at hj
    by_cases hji : j ≤ i
    · apply hw k j
      refine ⟨hk1, by omega, fun m hm1 hm2 => ?_⟩
      have := hwin m hm1 hm2
      rwa [e1 m (by omega), e1 k (by omega), e1 j hji] at this
    · have hj' : j = i + 1 := by omega
      subst hj'
      apply hl k (by omega)
      intro m hm1 hm2
      by_cases hmi : m ≤ i
      · have := hwin m hm1 (by omega)
        rwa [e1 m hmi, e1 k (by omega), e2] at this
      · have h1 := hc m (by omega) hm2
        have h2 := hwin i (by omega) (by omega)
        rw [e1 i le_rfl, e1 k (by omega), e2] at h2
        unfold InR at *; omega

/-! ### The fixed points of `push` -/

/-- Appending to a normal form that stays a normal form is `push`. -/
theorem push_of_nf {t : List ℕ} {y : ℕ} (h : NF (t ++ [y])) : push t y = t ++ [y] := by
  by_cases h0 : t = []
  · subst h0; simp [push_nil]
  by_cases hy : t = [y]
  · subst hy
    exfalso; exact ((nf_iff.mp h).1 0) ⟨by simp, by simp [ent]⟩
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hin : i = t.length - 1 := by
    by_contra hne
    have hlt : i + 1 < t.length := by omega
    apply (nf_iff.mp h).2 i t.length
    refine ⟨by omega, by simp, fun m hm1 hm2 => ?_⟩
    rw [ent_append_left _ hm2, ent_append_left _ hi, ent_append_right _ (le_refl _)]
    simpa using hc m hm1 hm2
  have : t.length - 1 + 1 = t.length := by omega
  rw [push, hcut, hin, this, List.take_length]

/-- Pushing the current top of a normal form changes nothing. -/
theorem push_of_last {t : List ℕ} {y : ℕ} (ht : NF t) (hlast : t.getLast? = some y) :
    push t y = t := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  by_cases hys : ys = []
  · subst hys; exact push_single_self y
  have h0 : ys ++ [y] ≠ [] := by simp
  have hy : ys ++ [y] ≠ [y] := by simpa using hys
  obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hy
  have hn : 1 ≤ ys.length := List.length_pos_iff.mpr hys
  have hlen : (ys ++ [y]).length = ys.length + 1 := by simp
  have hly : ent (ys ++ [y]) ys.length = y := by
    rw [ent_append_right _ (le_refl _)]; simp
  have hin : i = ys.length - 1 := by
    apply le_antisymm
    · by_contra hne
      apply hl (ys.length - 1) (by omega)
      intro k hk1 hk2
      have : k = ys.length := by omega
      subst this; rw [hly]; exact InR.right _ _
    · by_contra hne
      apply (nf_iff.mp ht).2 i ys.length
      refine ⟨by omega, by omega, fun m hm1 hm2 => ?_⟩
      rw [hly]; exact hc m hm1 (by omega)
  have : ys.length - 1 + 1 = ys.length := by omega
  rw [push, hcut, hin, this, List.take_append_of_le_length (le_refl _), List.take_length]

/-! ### Absorption: pushing an entry that the cut index of `y` already sees changes nothing -/

theorem push_push {t : List ℕ} (ht : NF t) {y z i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hz : InR z (ent t i) y) : push (push t z) y = push t y := by
  have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
  by_cases htz : t = [z]
  · subst htz; rw [push_single_self]
  obtain ⟨j, hj, hcj, hlj, hcutj⟩ := cut_spec h0 htz
  have hpz : push t z = t.take (j + 1) ++ [z] := by simp [push, hcutj]
  have hlen' : (t.take (j + 1) ++ [z]).length = j + 2 := by simp; omega
  have e1 : ∀ m ≤ j, ent (t.take (j + 1) ++ [z]) m = ent t m := fun m hm => ent_top hj hm
  have e2 : ent (t.take (j + 1) ++ [z]) (j + 1) = z := ent_top_new hj
  have ht'0 : t.take (j + 1) ++ [z] ≠ [] := by
    intro h; rw [h] at hlen'; simp at hlen'
  have ht'y : t.take (j + 1) ++ [z] ≠ [y] := by
    intro h; rw [h] at hlen'; simp at hlen'
  rw [hpz]
  by_cases hij : i ≤ j
  · have hc' : Cand (t.take (j + 1) ++ [z]) i y := by
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [e1 k hkj, e1 i hij]; exact hc k hk1 (by omega)
      · have : k = j + 1 := by omega
        rw [this, e2, e1 i hij]; exact hz
    have hl' : ∀ i' < i, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' hi'
      intro k hk1 hk2
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 := hcand j (by omega) (by omega)
        have h3 := hcand (j + 1) (by omega) (by omega)
        rw [e1 j le_rfl, e1 i' (by omega)] at h2
        rw [e2, e1 i' (by omega)] at h3
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    rw [List.take_append_of_le_length (by simp; omega), List.take_take]
    congr 1; omega
  · have hji : j < i := by omega
    have h1 : InR (ent t i) (ent t j) z := hcj i hji hi
    have hzeq : ent t i = z := by
      by_contra hne
      apply hl j hji
      intro k hk1 hk2
      have h2 := hcj k hk1 hk2
      unfold InR at *; omega
    have hij1 : i = j + 1 := by
      by_contra hne
      have hwin : Win t j i := ⟨by omega, hi, fun m hm1 hm2 => by
        have := hcj m hm1 (by omega); rw [hzeq]; exact this⟩
      exact (nf_iff.mp ht).2 j i hwin
    subst hij1
    have hc' : Cand (t.take (j + 1) ++ [z]) (j + 1) y := fun k hk1 hk2 => by omega
    have hl' : ∀ i' < j + 1, ¬ Cand (t.take (j + 1) ++ [z]) i' y := by
      intro i' hi' hcand
      apply hl i' (by omega)
      intro k hk1 hk2
      have h3 := hcand (j + 1) (by omega) (by omega)
      rw [e2, e1 i' (by omega)] at h3
      by_cases hkj : k ≤ j
      · rw [← e1 k hkj, ← e1 i' (by omega)]; exact hcand k hk1 (by omega)
      · have h1 := hcj k (by omega) hk2
        have h2 : InR (ent t j) (ent t i') y := by
          by_cases hij' : i' = j
          · subst hij'; exact InR.left _ _
          · have := hcand j (by omega) (by omega)
            rwa [e1 j le_rfl, e1 i' (by omega)] at this
        unfold InR at *; omega
    rw [push_eq ht'0 ht'y (by omega) hc' hl', hpy]
    congr 1
    have hh : (t.take (j + 1) ++ [z]).take (j + 1 + 1) = t.take (j + 1 + 1) := by
      rw [List.take_of_length_le (by omega), List.take_succ_eq_append_getElem (i := j + 1) (by omega),
        ← ent_eq_getElem (by omega), hzeq]
    rw [hh]

/-! ### Skipping a window -/

theorem foldl_push_inv {t : List ℕ} {x y i : ℕ} (h0 : t ≠ []) (hy : t ≠ [y])
    (hi : i < t.length) (hc : Cand t i y) (hl : ∀ i' < i, ¬ Cand t i' y)
    (hx : InR x (ent t i) y) :
    ∀ (m t' : List ℕ), NF t' → push t' y = push t y → (∀ w ∈ m, InR w x y) →
      NF (m.foldl push t') ∧ push (m.foldl push t') y = push t y := by
  intro m
  induction m with
  | nil => intro t' h1 h2 _; exact ⟨h1, h2⟩
  | cons w m ih =>
    intro t' h1 h2 hm
    have hpy : push t y = t.take (i + 1) ++ [y] := push_eq h0 hy hi hc hl
    have hlen : (push t y).length = i + 2 := by rw [hpy]; simp; omega
    have ht'0 : t' ≠ [] := by
      rintro rfl; rw [push_nil] at h2; rw [← h2] at hlen; simp at hlen
    have ht'y : t' ≠ [y] := by
      rintro rfl; rw [push_single_self] at h2; rw [← h2] at hlen; simp at hlen
    obtain ⟨i', hi', hc', hl', hcut'⟩ := cut_spec ht'0 ht'y
    have hpy' : push t' y = t'.take (i' + 1) ++ [y] := by simp [push, hcut']
    have htk : t'.take (i' + 1) = t.take (i + 1) := by
      rw [hpy'] at h2; rw [hpy] at h2; exact List.append_cancel_right h2
    have hii : i' = i := by
      have := congrArg List.length htk
      simp at this; omega
    subst hii
    have hent : ent t' i' = ent t i' := by
      have := congrArg (fun l => ent l i') htk
      simp only [ent_take (Nat.lt_succ_self i')] at this
      exact this
    have hw : InR w (ent t' i') y := by
      have := hm w (List.mem_cons_self ..)
      rw [hent]; unfold InR at *; omega
    have hnf' : NF t' := h1
    have hpp := push_push hnf' ht'0 ht'y hi' hc' hl' hw
    refine ih (push t' w) (nf_push h1 w) ?_ (fun w' hw' => hm w' (List.mem_cons_of_mem _ hw'))
    rw [hpp, h2]

theorem foldl_push_window {t : List ℕ} (ht : NF t) {x y : ℕ} (hlast : t.getLast? = some x)
    (m : List ℕ) (hm : ∀ z ∈ m, InR z x y) : (m ++ [y]).foldl push t = push t y := by
  by_cases hty : t = [y]
  · subst hty
    have hx : x = y := by simpa using hlast.symm
    subst hx
    have : ∀ m : List ℕ, (∀ z ∈ m, InR z x x) → (m ++ [x]).foldl push [x] = push [x] x := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons w m ih =>
        intro hm
        have hw : w = x := InR.self_iff.mp (hm w (List.mem_cons_self ..))
        subst hw
        simp only [List.cons_append, List.foldl_cons, push_single_self] at *
        exact ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    exact this m hm
  · have h0 : t ≠ [] := by rintro rfl; simp at hlast
    obtain ⟨i, hi, hc, hl, hcut⟩ := cut_spec h0 hty
    have hx : InR x (ent t i) y := by
      have hlt : t.length - 1 < t.length := by have := List.length_pos_iff.mpr h0; omega
      have hxe : ent t (t.length - 1) = x := by
        rw [ent_eq_getElem hlt]
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hlast
        exact Option.some.inj hlast
      by_cases hin : i = t.length - 1
      · rw [← hin] at hxe; rw [← hxe]; exact InR.left _ _
      · have := hc (t.length - 1) (by omega) hlt
        rwa [hxe] at this
    have := (foldl_push_inv h0 hty hi hc hl hx m t ht rfl hm).2
    rw [List.foldl_append]
    simpa using this

end Lax689794Proofs.Seq

end

end SourceModule3

-- Lax689794Proofs.Seq.Typical
section SourceModule4

/-!
# Lemma 3.2: the typical sequence is uniquely defined

`typical` (a stack algorithm, see `Stack.lean`) computes the *unique* normal form reachable
from `a` by the two operations of Def. 3.5.  The paper's proof is one line ("removability of
`a_k` is preserved by every operation"), which is not literally true at the level of
positions (two equal entries may each be removable, and removing one makes the other
irremovable); the real content is the confluence of the rewriting system, which is proved
here through the invariance of the stack algorithm under every single step
(`typical_red`, using the absorption lemma `push_push`).
-/

namespace Lax689794Proofs.Seq

theorem foldl_push_nf {t : List ℕ} (ht : NF t) (a : List ℕ) : NF (a.foldl push t) := by
  induction a generalizing t with
  | nil => exact ht
  | cons y a ih => exact ih (nf_push ht y)

theorem nf_typical (a : List ℕ) : NF (typical a) := foldl_push_nf nf_nil a

theorem typical_append (a b : List ℕ) : typical (a ++ b) = b.foldl push (typical a) := by
  simp [typical, List.foldl_append]

theorem typical_concat (a : List ℕ) (y : ℕ) : typical (a ++ [y]) = push (typical a) y := by
  simp [typical_append]

theorem typical_of_nf {a : List ℕ} (h : NF a) : typical a = a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a y ih =>
    rw [typical_concat, ih h.append_left]
    exact push_of_nf h

theorem typical_ne_nil {a : List ℕ} (h : a ≠ []) : typical a ≠ [] := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton b y _ => rw [typical_concat]; exact push_ne_nil _ _

/-- The stack invariant of one step: the algorithm cannot tell `a` from `b`. -/
theorem typical_red {a b : List ℕ} (h : Red a b) : typical a = typical b := by
  cases h with
  | dup l x r =>
    have e1 : l ++ x :: x :: r = (l ++ [x]) ++ (x :: r) := by simp
    have e2 : l ++ x :: r = (l ++ [x]) ++ r := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) (x :: r), typical_append (l ++ [x]) r]
    simp only [List.foldl_cons]
    rw [push_of_last hnf hlast]
  | typ l x m y r hm hz =>
    have e1 : l ++ x :: (m ++ y :: r) = (l ++ [x]) ++ ((m ++ [y]) ++ r) := by simp
    have e2 : l ++ x :: y :: r = (l ++ [x]) ++ (y :: r) := by simp
    have hnf : NF (typical (l ++ [x])) := nf_typical _
    have hlast : (typical (l ++ [x])).getLast? = some x := by
      rw [typical_concat]; exact push_getLast _ _
    rw [e1, e2, typical_append (l ++ [x]) ((m ++ [y]) ++ r), typical_append (l ++ [x]) (y :: r),
      List.foldl_append, foldl_push_window hnf hlast m hz]
    simp

theorem typical_reach {a b : List ℕ} (h : Reach a b) : typical a = typical b := by
  induction h with
  | refl => rfl
  | tail _ hr ih => rw [ih, typical_red hr]

/-- The typical sequence is reachable from `a` by the two operations. -/
theorem reach_typical (a : List ℕ) : Reach a (typical a) := by
  obtain ⟨b, hab, hb⟩ := exists_nf a
  have : typical a = b := by rw [typical_reach hab, typical_of_nf hb]
  rw [this]; exact hab

/-- **Lemma 3.2**: any normal form reachable from `a` is `typical a`. -/
theorem eq_typical_of_reach_nf {a b : List ℕ} (h : Reach a b) (hb : NF b) : b = typical a := by
  rw [typical_reach h, typical_of_nf hb]

end Lax689794Proofs.Seq

end SourceModule4

-- Lax689794Proofs.Seq.Ext
section SourceModule5

/-!
# Extensions of integer sequences (Def. 3.6) and Lemma 3.6

`Ext a a'` says `a' ∈ E(a)`: `a'` arises from `a` by repeating every entry at least once.
It is defined by the "stay or move" recursion on `a'` (each entry of `a'` is either another copy
of the current entry of `a`, or the first copy of the next one), which is decidable
(`extB`), and equivalent to the paper's index description `1 = t₁ < … < t_{n+1}` (see
`ext_cons_iff`, the block form).
-/

namespace Lax689794Proofs.Seq

theorem Ext.mem {a w : List ℕ} (h : Ext a w) {x : ℕ} : x ∈ w ↔ x ∈ a := by
  induction w generalizing a with
  | nil => rw [ext_nil_right] at h; subst h; simp
  | cons y w ih =>
    cases a with
    | nil => exact absurd h (ext_nil_cons _ _)
    | cons x0 a =>
      obtain ⟨rfl, h | h⟩ := ext_cons_cons.mp h
      · have := ih h; simp at *; tauto
      · have := ih h; simp at *; tauto

/-- **Lemma 3.6**: `a* ∈ E(a) → τ(a*) = τ(a)`. -/
theorem Ext.reach {a w : List ℕ} (h : Ext a w) : Reach w a := by
  induction w generalizing a with
  | nil => rw [ext_nil_right] at h; subst h; exact Relation.ReflTransGen.refl
  | cons y w ih =>
    cases a with
    | nil => exact absurd h (ext_nil_cons _ _)
    | cons x a =>
      obtain ⟨rfl, h | h⟩ := ext_cons_cons.mp h
      · have := (ih h).append_left [y]
        exact this.tail (Red.dup [] y a)
      · exact (ih h).append_left [y]

theorem Ext.typical {a w : List ℕ} (h : Ext a w) : typical w = typical a :=
  typical_reach h.reach

/-! ### Uniform stretching -/

/-! ### Lifting along an extension -/

end Lax689794Proofs.Seq

end SourceModule5

-- Lax689794Proofs.Seq.Dom
section SourceModule6

/-! ### `Lax689794Proofs.Seq.Rel` -/

section

/-!
# Entrywise order on sequences

`List.Forall₂ (· ≤ ·) a b` is "`a ≤ b`" of the paper (same length, `a_i ≤ b_i`).  Small helper
lemmas about it.
-/

namespace Lax689794Proofs.Seq

theorem LeSeq.append {a b c d : List ℕ} (h1 : LeSeq a b) (h2 : LeSeq c d) :
    LeSeq (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => simpa using h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

theorem LeSeq.zipWith_add {a b c d : List ℕ} (h1 : LeSeq a b) (h2 : LeSeq c d) :
    LeSeq (List.zipWith (· + ·) a c) (List.zipWith (· + ·) b d) := by
  induction h1 generalizing c d with
  | nil => simp
  | cons hab _ ih =>
    cases h2 with
    | nil => simp
    | cons hcd h2' =>
      simp only [List.zipWith_cons_cons]
      exact List.Forall₂.cons (Nat.add_le_add hab hcd) (ih h2')

theorem leSeq_replicate_left {x : ℕ} {m : List ℕ} (h : ∀ z ∈ m, x ≤ z) :
    LeSeq (List.replicate m.length x) m := by
  induction m with
  | nil => exact List.Forall₂.nil
  | cons z m ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h z (by simp)) (ih fun w hw => h w (by simp [hw]))

theorem leSeq_replicate_right {x : ℕ} {m : List ℕ} (h : ∀ z ∈ m, z ≤ x) :
    LeSeq m (List.replicate m.length x) := by
  induction m with
  | nil => exact List.Forall₂.nil
  | cons z m ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h z (by simp)) (ih fun w hw => h w (by simp [hw]))

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Seq.Dom` -/

section

/-!
# The dominance preorder `≺` (Defs 3.7; Lemmas 3.7, 3.9, 3.10; Cor. 3.8, 3.11)

`Dom a b` is `a ≺ b`: there are extensions `a* ∈ E(a)`, `b* ∈ E(b)` of the same length with
`a* ≤ b*`.  `DomEquiv a b` is `a ≡ b`.
-/

namespace Lax689794Proofs.Seq

/-! ### Lemma 3.9 / 3.10 -/

/-- `n` has an extension lying entrywise below `a` (in particular of the length of `a`). -/
def Below (a n : List ℕ) : Prop := ∃ n', Ext n n' ∧ LeSeq n' a

/-- `n` has an extension lying entrywise above `a` (in particular of the length of `a`). -/
def Above (a n : List ℕ) : Prop := ∃ n', Ext n n' ∧ LeSeq a n'

theorem Below.refl (a : List ℕ) : Below a a := ⟨a, Ext.refl a, LeSeq.refl a⟩

theorem Above.refl (a : List ℕ) : Above a a := ⟨a, Ext.refl a, LeSeq.refl a⟩

theorem Below.trans {a b c : List ℕ} (h1 : Below a b) (h2 : Below b c) : Below a c := by
  obtain ⟨b', hb', hba⟩ := h1
  obtain ⟨c', hc', hcb⟩ := h2
  obtain ⟨x, hx, hxb⟩ := ext_lift hb' hcb
  exact ⟨x, hc'.trans hx, LeSeq.trans hxb hba⟩

theorem Above.trans {a b c : List ℕ} (h1 : Above a b) (h2 : Above b c) : Above a c := by
  obtain ⟨b', hb', hab⟩ := h1
  obtain ⟨c', hc', hbc⟩ := h2
  obtain ⟨x, hx, hxb⟩ := ext_lift (R := fun p q => q ≤ p) hb' hbc.flip'
  exact ⟨x, hc'.trans hx, LeSeq.trans hab (LeSeq.flip hxb)⟩

theorem Below.append {a1 a2 b1 b2 : List ℕ} (h1 : Below a1 b1) (h2 : Below a2 b2) :
    Below (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  exact ⟨x ++ y, hx.append hy, hxa.append hya⟩

theorem Above.append {a1 a2 b1 b2 : List ℕ} (h1 : Above a1 b1) (h2 : Above a2 b2) :
    Above (a1 ++ a2) (b1 ++ b2) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hya⟩ := h2
  exact ⟨x ++ y, hx.append hy, hxa.append hya⟩

theorem Below.dom {a n : List ℕ} (h : Below a n) : Dom n a :=
  let ⟨n', hn', hle⟩ := h
  ⟨n', a, hn', Ext.refl a, hle⟩

theorem Above.dom {a n : List ℕ} (h : Above a n) : Dom a n :=
  let ⟨n', hn', hle⟩ := h
  ⟨a, n', Ext.refl a, hn', hle⟩

/-- The interior of a window lies between its ends: the window is `≡` to its two ends, from
below. -/
theorem below_window {x y : ℕ} {m : List ℕ} (hz : ∀ z ∈ m, InR z x y) :
    Below (x :: (m ++ [y])) [x, y] := by
  by_cases hxy : x ≤ y
  · refine ⟨List.replicate (m.length + 1) x ++ [y], ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨m.length, [y], by simp, Ext.refl [y]⟩
    · rw [List.replicate_succ, List.cons_append]
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_left fun z hzm => by have := hz z hzm; unfold InR at this; omega
  · refine ⟨x :: List.replicate (m.length + 1) y, ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨0, List.replicate (m.length + 1) y, by simp,
        by simpa using ext_replicate (x := y) (p := 1) (q := m.length + 1) (by omega) (by omega)⟩
    · rw [List.replicate_succ']
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_left fun z hzm => by have := hz z hzm; unfold InR at this; omega

theorem above_window {x y : ℕ} {m : List ℕ} (hz : ∀ z ∈ m, InR z x y) :
    Above (x :: (m ++ [y])) [x, y] := by
  by_cases hxy : x ≤ y
  · refine ⟨x :: List.replicate (m.length + 1) y, ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨0, List.replicate (m.length + 1) y, by simp,
        by simpa using ext_replicate (x := y) (p := 1) (q := m.length + 1) (by omega) (by omega)⟩
    · rw [List.replicate_succ']
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_right fun z hzm => by have := hz z hzm; unfold InR at this; omega
  · refine ⟨List.replicate (m.length + 1) x ++ [y], ?_, ?_⟩
    · exact ext_cons_iff.mpr ⟨m.length, [y], by simp, Ext.refl [y]⟩
    · rw [List.replicate_succ, List.cons_append]
      refine List.Forall₂.cons (Nat.le_refl x) (LeSeq.append ?_ (LeSeq.refl [y]))
      exact leSeq_replicate_right fun z hzm => by have := hz z hzm; unfold InR at this; omega

/-- **Lemma 3.9** (one operation): the result of an operation has an extension below `a` and
one above `a`, of the length of `a`; hence `a' ≡ a`. -/
theorem below_of_red {a b : List ℕ} (h : Red a b) : Below a b := by
  cases h with
  | dup l x r =>
    refine ⟨l ++ x :: x :: r, ?_, LeSeq.refl _⟩
    have := Ext.append (Ext.refl l) (Ext.append (ext_replicate (x := x) (p := 1) (q := 2) (by omega)
      (by omega)) (Ext.refl r))
    simpa using this
  | typ l x m y r hm hz =>
    have := Below.append (Below.refl l) (Below.append (below_window hz) (Below.refl r))
    simpa using this

theorem above_of_red {a b : List ℕ} (h : Red a b) : Above a b := by
  cases h with
  | dup l x r =>
    refine ⟨l ++ x :: x :: r, ?_, LeSeq.refl _⟩
    have := Ext.append (Ext.refl l) (Ext.append (ext_replicate (x := x) (p := 1) (q := 2) (by omega)
      (by omega)) (Ext.refl r))
    simpa using this
  | typ l x m y r hm hz =>
    have := Above.append (Above.refl l) (Above.append (above_window hz) (Above.refl r))
    simpa using this

theorem below_of_reach {a b : List ℕ} (h : Reach a b) : Below a b := by
  induction h with
  | refl => exact Below.refl _
  | tail _ hr ih => exact ih.trans (below_of_red hr)

theorem above_of_reach {a b : List ℕ} (h : Reach a b) : Above a b := by
  induction h with
  | refl => exact Above.refl _
  | tail _ hr ih => exact ih.trans (above_of_red hr)

/-- **Lemma 3.10**: `τ(a)` has an extension of the length of `a` below `a` and one above `a`. -/
theorem below_typical (a : List ℕ) : Below a (typical a) := below_of_reach (reach_typical a)

theorem above_typical (a : List ℕ) : Above a (typical a) := above_of_reach (reach_typical a)

/-- **Lemma 3.10**: `τ(a) ≡ a`. -/
theorem domEquiv_typical (a : List ℕ) : DomEquiv (typical a) a :=
  ⟨(below_typical a).dom, (above_typical a).dom⟩

/-- **Corollary 3.11**: `a ≺ b ↔ τ(a) ≺ τ(b)`. -/
theorem dom_typical_iff {a b : List ℕ} : Dom a b ↔ Dom (typical a) (typical b) := by
  constructor
  · intro h
    exact ((domEquiv_typical a).1.trans h).trans (domEquiv_typical b).2
  · intro h
    exact ((domEquiv_typical a).2.trans h).trans (domEquiv_typical b).1

/-- Extensions are equivalent (Lemma 3.9 for repetitions). -/
theorem domEquiv_of_ext {a a' : List ℕ} (h : Ext a a') : DomEquiv a' a :=
  ⟨⟨a', a', Ext.refl a', h, LeSeq.refl _⟩, ⟨a', a', h, Ext.refl a', LeSeq.refl _⟩⟩

/-! ### `≺` is decidable: the alignment recursion

`domB (x :: a) (y :: b)` walks a monotone lattice path: the current entries must satisfy
`x ≤ y`, and then either both sequences end, or one of them advances, or both do. -/

end Lax689794Proofs.Seq

end

end SourceModule6

-- Lax689794Proofs.Chars.Defs
section SourceModule7

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## the characteristic trees -/

namespace CT

theorem norm_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : norm (node S y ks) = normNode S y (normL ks) := rfl

/-! ### join -/

/-! ### introduce -/

/-! ### dominance -/

/-! ### well-formed characteristics -/

end CT

end Lax689794Proofs.Chars

/-! ## the characteristic of a real rooted decomposition -/

end SourceModule7

-- Lax689794Proofs.Seq.Concat
section SourceModule9

/-!
# Concatenation and splits (Lemmas 3.17–3.20, Def. 3.10)

Concatenation `∘ab` of the paper is `a ++ b`.
-/

namespace Lax689794Proofs.Seq

theorem typical_append_typical_right (a b : List ℕ) :
    typical (a ++ b) = typical (a ++ typical b) :=
  typical_reach ((reach_typical b).append_left a)

/-! ### Splits (Def. 3.10) -/

/-! ### Lemma 3.20 -/

end Lax689794Proofs.Seq

end SourceModule9

-- Lax689794Proofs.Seq.Symmetry
section SourceModule10

/-!
# Symmetries of `τ` (Althaus–Ziegler (H1), (H3))

* reversal: `typical a.reverse = (typical a).reverse`;
* shift: `typical (a.map (· + c)) = (typical a).map (· + c)` (and the subtraction version).
-/

namespace Lax689794Proofs.Seq

/-! ### Reversal -/

/-! ### Shifting by a constant -/

theorem ent_map_add {a : List ℕ} {c i : ℕ} (h : i < a.length) :
    ent (a.map (· + c)) i = ent a i + c := by
  rw [ent_eq_getElem (by simpa using h), ent_eq_getElem h]; simp

theorem InR.add_iff {z x y c : ℕ} : InR (z + c) (x + c) (y + c) ↔ InR z x y := by
  unfold InR; omega

theorem nf_map_add {a : List ℕ} (c : ℕ) (h : NF a) : NF (a.map (· + c)) := by
  obtain ⟨hd, hw⟩ := nf_iff.mp h
  rw [nf_iff]
  refine ⟨fun k hk => ?_, fun k j hwin => ?_⟩
  · obtain ⟨h1, h2⟩ := hk
    simp only [List.length_map] at h1
    rw [ent_map_add (by omega), ent_map_add h1] at h2
    exact hd k ⟨h1, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := hwin
    simp only [List.length_map] at h2
    apply hw k j
    refine ⟨h1, h2, fun m hm1 hm2 => ?_⟩
    have := h3 m hm1 hm2
    rw [ent_map_add (by omega), ent_map_add (by omega), ent_map_add h2] at this
    exact InR.add_iff.mp this

theorem Red.map_add {a b : List ℕ} (c : ℕ) (h : Red a b) :
    Red (a.map (· + c)) (b.map (· + c)) := by
  cases h with
  | dup l x r => simpa using Red.dup (l.map (· + c)) (x + c) (r.map (· + c))
  | typ l x m y r hm hz =>
    simpa using Red.typ (l.map (· + c)) (x + c) (m.map (· + c)) (y + c) (r.map (· + c))
      (by simpa using hm) (fun z hz' => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
        exact InR.add_iff.mpr (hz w hw))

theorem Reach.map_add {a b : List ℕ} (c : ℕ) (h : Reach a b) :
    Reach (a.map (· + c)) (b.map (· + c)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.map_add c)

/-- (H3): `τ` commutes with adding a constant. -/
theorem typical_map_add (a : List ℕ) (c : ℕ) :
    typical (a.map (· + c)) = (typical a).map (· + c) :=
  (eq_typical_of_reach_nf ((reach_typical a).map_add c) (nf_map_add c (nf_typical a))).symm

/-- (H3) for subtraction, when the constant is below every entry. -/
theorem typical_map_sub (a : List ℕ) (c : ℕ) (h : ∀ x ∈ a, c ≤ x) :
    typical (a.map (· - c)) = (typical a).map (· - c) := by
  have h1 : (a.map (· - c)).map (· + c) = a := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id a]
    apply List.map_congr_left
    intro x hx; simp [Nat.sub_add_cancel (h x hx)]
  have h2 := typical_map_add (a.map (· - c)) c
  rw [h1] at h2
  have h3 : (typical a).map (· - c) = typical (a.map (· - c)) := by
    rw [h2, List.map_map]
    have : ((fun x => x - c) ∘ fun x => x + c) = id := by funext x; simp
    rw [this, List.map_id]
  exact h3.symm

end Lax689794Proofs.Seq

end SourceModule10

-- Lax689794Proofs.Seq.Structure
section SourceModule11

/-!
# Structure of typical sequences (Bodlaender–Kloks, Lemma 3.3)

* `maxOf`, `minOf` and the invariance of the set of upper (lower) bounds under the two
  operations, hence `maxOf (typical a) = maxOf a` (**Lemma 3.3 (i)**);
* the *spiral lemma*: if `NF (u ++ [w])` and `w` is strictly above (below) every entry of `u`,
  then the last entry of `u` is a strict minimum (maximum) of `u`; consequently such a `u` has
  pairwise distinct entries and is uniquely determined by its set of values;
* the *extreme lemma*: a non-empty normal form contains its minimum exactly once or its maximum
  exactly once;
* **Lemma 3.3 (ii)**: `(typical a).length ≤ 2 * maxOf a + 1`.
-/

namespace Lax689794Proofs.Seq

/-! ### Maximum and minimum -/

/-- The maximum entry (`0` for the empty list). -/
def maxOf (a : List ℕ) : ℕ := a.foldr max 0

theorem maxOf_nil : maxOf [] = 0 := rfl

theorem maxOf_cons (x : ℕ) (a : List ℕ) : maxOf (x :: a) = max x (maxOf a) := rfl

theorem le_maxOf {a : List ℕ} {x : ℕ} (h : x ∈ a) : x ≤ maxOf a := by
  induction a with
  | nil => simp at h
  | cons y t ih =>
    rw [maxOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxOf_le {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) : maxOf a ≤ L := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons y t ih =>
    rw [maxOf_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem maxOf_mem {a : List ℕ} (h : a ≠ []) : maxOf a ∈ a := by
  induction a with
  | nil => exact absurd rfl h
  | cons y t ih =>
    rw [maxOf_cons]
    by_cases ht : t = []
    · subst ht; rw [maxOf_nil]; simp
    · rcases max_choice y (maxOf t) with e | e
      · rw [e]; simp
      · rw [e]; exact List.mem_cons_of_mem _ (ih ht)

/-! ### Lemma 3.3 (i): the bounds are invariant -/

theorem Red.upper_iff {a b : List ℕ} (h : Red a b) (L : ℕ) :
    (∀ x ∈ b, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := by
  constructor
  · intro hb
    cases h with
    | dup l x r =>
      intro z hz
      apply hb z
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    | typ l x m y r hm hz =>
      intro z hzm
      have hx := hb x (by simp)
      have hy := hb y (by simp)
      simp only [List.mem_append, List.mem_cons] at hzm
      by_cases hzz : z ∈ m
      · have := hz z hzz
        unfold InR at this; omega
      · apply hb z
        simp only [List.mem_append, List.mem_cons]
        tauto
  · intro ha x hx; exact ha x (h.sublist.subset hx)

theorem Reach.upper_iff {a b : List ℕ} (h : Reach a b) (L : ℕ) :
    (∀ x ∈ b, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hr ih => exact (hr.upper_iff L).trans ih

/-- Every entry of the typical sequence occurs in the original sequence. -/
theorem mem_of_mem_typical {a : List ℕ} {x : ℕ} (h : x ∈ typical a) : x ∈ a :=
  (reach_typical a).sublist.subset h

/-- **Lemma 3.3 (i)**, in the form of bounds. -/
theorem typical_upper_iff (a : List ℕ) (L : ℕ) :
    (∀ x ∈ typical a, x ≤ L) ↔ ∀ x ∈ a, x ≤ L := (reach_typical a).upper_iff L

/-- **Lemma 3.3 (i)**: the maximum is invariant. -/
theorem maxOf_typical (a : List ℕ) : maxOf (typical a) = maxOf a := by
  apply le_antisymm
  · exact maxOf_le ((typical_upper_iff a _).2 fun x hx => le_maxOf hx)
  · exact maxOf_le fun x hx =>
      (typical_upper_iff a (maxOf (typical a))).1 (fun y hy => le_maxOf hy) x hx

/-! ### Windows and repetitions at the level of lists -/

/-! ### The spiral lemma -/

/-! ### Extremes of a normal form -/

/-! ### Lemma 3.3 (ii): the length bound -/

end Lax689794Proofs.Seq

end SourceModule11

-- Lax689794Proofs.Chars.Norm
section SourceModule12

/-!
# The normal form `norm`: basic API and idempotence (work package C1)

* `keep S k` — the kid `k` of a run labelled `S` is *not* junk (a leaf run whose label lies in `S` is junk);
* `normF S y F` — `normNode` as a function of the *filtered* kids (`normNode_eq` is `rfl`);
* `Nf` — the syntactic normal forms; `norm_nf : Nf (norm q)`, `nf_norm : Nf q → norm q = q`, hence `norm_idem`;
* `verts_norm : verts (norm q) = verts q`, `S_norm : (norm q).S = q.S`;
* sorting API (`sortKids` is a stable merge sort on keys).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## `keep`, `normF` -/

/-- The kid survives the pruning (rule (i)). -/
def keep (S : Finset ℕ) (k : CT) : Bool := !(k.isLeaf && decide (k.S ⊆ S))

theorem keep_eq_true_iff {S : Finset ℕ} {k : CT} : keep S k = true ↔ ¬ (k.kids = [] ∧ k.S ⊆ S) := by
  simp [keep, isLeaf]
  tauto

theorem keep_eq_false_iff {S : Finset ℕ} {k : CT} : keep S k = false ↔ (k.kids = [] ∧ k.S ⊆ S) := by
  have := @keep_eq_true_iff S k
  rw [← Bool.not_eq_true, this]; tauto

/-- `normNode` as a function of the filtered kids. -/
def normF (S : Finset ℕ) (y : List ℕ) : List CT → CT
  | [] => node S (y.take 1) []
  | [k] => if k.S = S then node S (typical (y ++ k.y)) k.kids else node S y [k]
  | ks' => node S y (sortKids S ks')

theorem normF_nil (S : Finset ℕ) (y : List ℕ) : normF S y [] = node S (y.take 1) [] := rfl

theorem normF_single (S : Finset ℕ) (y : List ℕ) (k : CT) :
    normF S y [k] = if k.S = S then node S (typical (y ++ k.y)) k.kids else node S y [k] := rfl

theorem normF_ge2 (S : Finset ℕ) (y : List ℕ) (a b : CT) (t : List CT) :
    normF S y (a :: b :: t) = node S y (sortKids S (a :: b :: t)) := rfl

theorem normL_eq_map (ks : List CT) : normL ks = ks.map norm := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [normL, ih]

theorem relabelL_eq_map (f : Finset ℕ → Finset ℕ) (ks : List CT) : relabelL f ks = ks.map (relabel f) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [relabelL, ih]

theorem norm_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    norm (node S y ks) = normF S y ((ks.map norm).filter (keep S)) := by
  rw [norm_node, normL_eq_map]; rfl

theorem relabel_node (f : Finset ℕ → Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    relabel f (node S y ks) = node (f S) y (ks.map (relabel f)) := by
  simp [relabel, relabelL_eq_map]

theorem verts_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    verts (node S y ks) = S ∪ vertsL ks := rfl

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

theorem mem_verts {v : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} :
    v ∈ verts (node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts_node, mem_vertsL]

theorem S_le_verts (k : CT) : k.S ⊆ verts k := by
  cases k; simp [S, verts]

theorem verts_le_of_kid {q k : CT} (h : k ∈ q.kids) : verts k ⊆ verts q := by
  cases q with
  | node S y ks =>
    intro v hv
    exact mem_verts.2 (Or.inr ⟨k, h, hv⟩)

/-! ## the sorting -/

theorem sortKids_perm (S : Finset ℕ) (l : List CT) : (sortKids S l).Perm l := List.mergeSort_perm _ _

theorem mem_sortKids {S : Finset ℕ} {l : List CT} {k : CT} : k ∈ sortKids S l ↔ k ∈ l :=
  (sortKids_perm S l).mem_iff

theorem length_sortKids (S : Finset ℕ) (l : List CT) : (sortKids S l).length = l.length :=
  (sortKids_perm S l).length_eq

theorem sortKids_pairwise (S : Finset ℕ) (l : List CT) :
    (sortKids S l).Pairwise (fun a b => key S a ≤ key S b) := by
  have := List.pairwise_mergeSort (le := fun a b : CT => decide (key S a ≤ key S b))
    (by intro a b c h1 h2; simp at *; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total _ _) l
  simpa [sortKids] using this

theorem sortKids_of_pairwise {S : Finset ℕ} {l : List CT} (h : l.Pairwise (fun a b => key S a ≤ key S b)) :
    sortKids S l = l := by
  unfold sortKids
  exact List.mergeSort_of_pairwise (by simpa using h)

theorem sortKids_ne_nil {S : Finset ℕ} {l : List CT} (h : l ≠ []) : sortKids S l ≠ [] := by
  intro e; apply h
  have := length_sortKids S l; rw [e] at this
  exact List.length_eq_zero_iff.1 this.symm

theorem sortKids_idem (S : Finset ℕ) (l : List CT) : sortKids S (sortKids S l) = sortKids S l :=
  sortKids_of_pairwise (sortKids_pairwise S l)

/-! ## normal forms and idempotence -/

/-- The shape of a normalised kid list below a run labelled `S`. -/
def Shaped (S : Finset ℕ) (ks : List CT) : Prop :=
  ks ≠ [] ∧ (∀ k ∈ ks, ¬ (k.kids = [] ∧ k.S ⊆ S)) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
    (2 ≤ ks.length → sortKids S ks = ks)

mutual
/-- Syntactic normal forms. -/
def Nf : CT → Prop
  | node S y ks => NfL ks ∧ (ks = [] → y.length ≤ 1) ∧ (ks ≠ [] → Shaped S ks)
def NfL : List CT → Prop
  | [] => True
  | k :: ks => Nf k ∧ NfL ks
end

theorem NfL_iff {ks : List CT} : NfL ks ↔ ∀ k ∈ ks, Nf k := by
  induction ks with
  | nil => simp [NfL]
  | cons k ks ih => simp [NfL, ih]

theorem normNode_nf (S : Finset ℕ) (y : List ℕ) (K : List CT) (h : ∀ k ∈ K, Nf k) :
    Nf (normF S y (K.filter (keep S))) := by
  have hf : ∀ k ∈ K.filter (keep S), Nf k ∧ ¬ (k.kids = [] ∧ k.S ⊆ S) := by
    intro k hk
    rw [List.mem_filter] at hk
    exact ⟨h k hk.1, keep_eq_true_iff.1 hk.2⟩
  generalize K.filter (keep S) = F at hf
  match F, hf with
  | [], _ =>
    simp only [normF_nil, Nf]
    refine ⟨trivial, fun _ => by simp, fun h => absurd rfl h⟩
  | [k], hf =>
    rw [normF_single]
    obtain ⟨hk, hkp⟩ := hf k (by simp)
    split_ifs with hS
    · -- merge
      obtain ⟨Sk, yk, kk⟩ := k
      simp only [Nf, CT.S] at hk hS hkp
      have hkk : kk ≠ [] := by
        intro e; subst e; exact hkp ⟨rfl, by rw [hS]⟩
      subst hS
      simp only [Nf, CT.kids]
      exact ⟨hk.1, fun e => absurd e hkk, fun _ => hk.2.2 hkk⟩
    · simp only [Nf]
      refine ⟨⟨hk, trivial⟩, fun e => by simp at e, fun _ => ?_⟩
      refine ⟨by simp, by simpa using hkp, ?_, by simp⟩
      intro k' hk'
      have : k = k' := by simpa using hk'
      subst this; exact hS
  | a :: b :: t, hf =>
    rw [normF_ge2]
    simp only [Nf]
    have hne : sortKids S (a :: b :: t) ≠ [] := sortKids_ne_nil (by simp)
    refine ⟨?_, fun e => absurd e hne, fun _ => ?_⟩
    · rw [NfL_iff]; intro k hk; rw [mem_sortKids] at hk; exact (hf k hk).1
    · refine ⟨hne, ?_, ?_, ?_⟩
      · intro k hk; rw [mem_sortKids] at hk; exact (hf k hk).2
      · intro k hk; have := length_sortKids S (a :: b :: t); rw [hk] at this; simp at this
      · intro _; exact sortKids_idem S _

mutual
theorem norm_nf_rec : ∀ q : CT, Nf (norm q)
  | node S y ks => by
    rw [norm_node']
    apply normNode_nf
    have := normL_nf_rec ks
    rw [normL_eq_map, NfL_iff] at this
    exact this
theorem normL_nf_rec : ∀ ks : List CT, NfL (normL ks)
  | [] => trivial
  | k :: ks => ⟨norm_nf_rec k, normL_nf_rec ks⟩
end

/-! ## `norm` keeps the vertices and the root label -/

theorem normF_S (S : Finset ℕ) (y : List ℕ) (F : List CT) : (normF S y F).S = S := by
  match F with
  | [] => rfl
  | [k] => rw [normF_single]; split_ifs <;> rfl
  | a :: b :: t => rfl

/-- Pruned kids lie inside the parent's label. -/
theorem verts_le_of_not_keep {S : Finset ℕ} {k : CT} (h : keep S k = false) : verts k ⊆ S := by
  obtain ⟨h1, h2⟩ := keep_eq_false_iff.1 h
  cases k with
  | node Sk yk kk =>
    simp only [CT.kids, CT.S] at h1 h2; subst h1
    simpa [verts, vertsL] using h2

theorem mem_verts_normF {S : Finset ℕ} {y : List ℕ} {K : List CT} {v : ℕ}
    (hv : v ∈ verts (normF S y (K.filter (keep S)))) : v ∈ S ∨ ∃ k ∈ K, v ∈ verts k := by
  have hf : ∀ k ∈ K.filter (keep S), k ∈ K := fun k hk => (List.mem_filter.1 hk).1
  generalize K.filter (keep S) = F at hv hf
  match F, hv, hf with
  | [], hv, _ => left; simpa [normF_nil, verts, vertsL] using hv
  | [k], hv, hf =>
    rw [normF_single] at hv
    split_ifs at hv with hS
    · rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
      · left; exact h
      · right; refine ⟨k, hf k (by simp), ?_⟩
        exact verts_le_of_kid (q := k) hk' h
    · rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
      · left; exact h
      · right; simp at hk'; subst hk'; exact ⟨k', hf k' (by simp), h⟩
  | a :: b :: t, hv, hf =>
    rw [normF_ge2] at hv
    rcases mem_verts.1 hv with h | ⟨k', hk', h⟩
    · left; exact h
    · right; rw [mem_sortKids] at hk'; exact ⟨k', hf k' hk', h⟩

theorem mem_verts_of_mem_verts_normF {S : Finset ℕ} {y : List ℕ} {K : List CT} {v : ℕ}
    (hv : ∃ k ∈ K, v ∈ verts k) : v ∈ verts (normF S y (K.filter (keep S))) ∨ v ∈ S := by
  obtain ⟨k, hk, hvk⟩ := hv
  by_cases hkeep : keep S k = true
  · left
    have hmem : k ∈ K.filter (keep S) := List.mem_filter.2 ⟨hk, hkeep⟩
    have hf : ∀ k' ∈ K.filter (keep S), True := fun _ _ => trivial
    generalize K.filter (keep S) = F at hmem
    match F, hmem with
    | [], hmem => simp at hmem
    | [k'], hmem =>
      have : k = k' := by simpa using hmem
      subst this
      rw [normF_single]
      split_ifs with hS
      · -- merged: `v ∈ verts k`
        cases k with
        | node Sk yk kk =>
          simp only [CT.S] at hS; subst hS
          rw [mem_verts]; rw [mem_verts] at hvk; exact hvk
      · rw [mem_verts]; right; exact ⟨k, by simp, hvk⟩
    | a :: b :: t, hmem =>
      rw [normF_ge2, mem_verts]; right
      exact ⟨k, mem_sortKids.2 hmem, hvk⟩
  · right
    rw [Bool.not_eq_true] at hkeep
    exact verts_le_of_not_keep hkeep hvk

mutual
theorem verts_norm_rec : ∀ q : CT, verts (norm q) = verts q
  | node S y ks => by
    have ih := vertsL_normL_rec ks
    have hK : ∀ v, (∃ k ∈ ks.map norm, v ∈ verts k) ↔ (∃ k ∈ ks, v ∈ verts k) := by
      intro v; rw [← mem_vertsL, ← mem_vertsL, ← normL_eq_map, ih]
    ext v
    rw [norm_node']
    constructor
    · intro hv
      rcases mem_verts_normF hv with h | h
      · exact mem_verts.2 (Or.inl h)
      · exact mem_verts.2 (Or.inr ((hK v).1 h))
    · intro hv
      have hSv : S ⊆ verts (normF S y ((ks.map norm).filter (keep S))) := by
        have := S_le_verts (normF S y ((ks.map norm).filter (keep S)))
        rwa [normF_S] at this
      rcases mem_verts.1 hv with h | h
      · exact hSv h
      · rcases mem_verts_of_mem_verts_normF ((hK v).2 h) with h' | h'
        · exact h'
        · exact hSv h'
theorem vertsL_normL_rec : ∀ ks : List CT, vertsL (normL ks) = vertsL ks
  | [] => rfl
  | k :: ks => by rw [normL, vertsL, vertsL, verts_norm_rec k, vertsL_normL_rec ks]
end

theorem verts_norm_pair : (type_of% @verts_norm_rec) ∧ (type_of% @vertsL_normL_rec) :=
  ⟨@verts_norm_rec, @vertsL_normL_rec⟩

theorem verts_norm : type_of% @verts_norm_rec := verts_norm_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule12

-- Lax689794Proofs.Chars.JoinShape
section SourceModule13

/-!
# Characteristics through the analysis: `norm (profF f B t) = (analyze B t).charF f` (C3)

The normal form of a profile depends on the *shape and labels* of the tree only; the sizes enter through the exact
sequences of the chains.  We make this precise: for an arbitrary "size function" `f : Finset ℕ → ℕ` on bags,

* `RT.profF f B t` is the profile of `t` with sizes `f X` instead of `|X|`;
* `AR.charF f` reads a characteristic off an analysis with sizes `f (bag)`;
* `norm_profF : norm (profF f B t) = (analyze B t).charF f`.

Since `analyze B t` does not depend on `f`, the characteristics of `t` and of its restrictions (whose sizes are
`|X ∩ U|`) are all read off the *same* analysis.  This is what makes the exact join layer a run-wise statement.
-/

namespace Lax689794Proofs.Trees.RT

open Lax689794Proofs.Chars

mutual
/-- The profile with sizes `f X` (instead of `|X|`). -/
def profF (f : Finset ℕ → ℕ) (B : Finset ℕ) : RT → CT
  | .node X ks => .node (X ∩ B) [f X] (profFL f B ks)
def profFL (f : Finset ℕ → ℕ) (B : Finset ℕ) : List RT → List CT
  | [] => []
  | k :: ks => profF f B k :: profFL f B ks
end

theorem profFL_eq (f : Finset ℕ → ℕ) (B : Finset ℕ) : ∀ ks : List RT, profFL f B ks = ks.map (profF f B)
  | [] => rfl
  | k :: ks => by simp [profFL, profFL_eq f B ks]

theorem profF_node (f : Finset ℕ → ℕ) (B X : Finset ℕ) (ks : List RT) :
    profF f B (.node X ks) = .node (X ∩ B) [f X] (ks.map (profF f B)) := by
  simp [profF, profFL_eq]

theorem prof_node (B X : Finset ℕ) (ks : List RT) :
    prof B (.node X ks) = .node (X ∩ B) [X.card] (ks.map (prof B)) := by
  have h : ∀ ks : List RT, profL B ks = ks.map (prof B) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [profL, ih]
  simp [prof, h]

theorem prof_eq_profF (B : Finset ℕ) : ∀ t : RT, prof B t = profF Finset.card B t := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [prof_node, profF_node]
    congr 1
    exact List.map_congr_left ih

end Lax689794Proofs.Trees.RT

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## induction on `AR` -/

mutual
theorem AR.ind_rec {P : AR → Prop} (h : ∀ S c ks, (∀ k ∈ ks, P k) → P (.run S c ks)) : ∀ r, P r
  | .run S c ks => h S c ks (AR.indL_rec h ks)
theorem AR.indL_rec {P : AR → Prop} (h : ∀ S c ks, (∀ k ∈ ks, P k) → P (.run S c ks)) :
    ∀ ks : List AR, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ AR.ind_rec h k'
    · exact AR.indL_rec h ks k hk
end

theorem AR.ind_pair : (type_of% @AR.ind_rec) ∧ (type_of% @AR.indL_rec) :=
  ⟨@AR.ind_rec, @AR.indL_rec⟩

theorem AR.ind : type_of% @AR.ind_rec := AR.ind_pair.1

/-! ## `charF` -/

mutual
/-- The characteristic read off an analysis, with sizes `f (bag)` along the chains. -/
def AR.charF (f : Finset ℕ → ℕ) : AR → CT
  | .run S c ks => CT.node S (typical (c.map (fun n => f n.bag))) (AR.charFL f ks)
def AR.charFL (f : Finset ℕ → ℕ) : List AR → List CT
  | [] => []
  | k :: ks => AR.charF f k :: AR.charFL f ks
end

theorem AR.charFL_eq (f : Finset ℕ → ℕ) : ∀ ks : List AR, AR.charFL f ks = ks.map (AR.charF f)
  | [] => rfl
  | k :: ks => by simp [AR.charFL, AR.charFL_eq f ks]

theorem AR.charF_run (f : Finset ℕ → ℕ) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.charF f (.run S c ks) = CT.node S (typical (c.map (fun n => f n.bag))) (ks.map (AR.charF f)) := by
  simp [AR.charF, AR.charFL_eq]

theorem AR.charL_eq : ∀ ks : List AR, AR.charL ks = ks.map AR.char
  | [] => rfl
  | k :: ks => by simp [AR.charL, AR.charL_eq ks]

theorem AR.char_run (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.char (.run S c ks) = CT.node S (typical (c.map (fun n => n.bag.card))) (ks.map AR.char) := by
  simp [AR.char, AR.charL_eq]

theorem AR.char_eq_charF : ∀ r : AR, AR.char r = AR.charF Finset.card r := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.char_run, AR.charF_run]
    congr 1
    exact List.map_congr_left ih

@[simp] theorem AR.S_charF (f : Finset ℕ → ℕ) (r : AR) : (AR.charF f r).S = r.S := by
  cases r; rfl

theorem AR.isLeaf_charF (f : Finset ℕ → ℕ) (r : AR) : (AR.charF f r).isLeaf = r.isLeaf := by
  cases r with
  | run S c ks => cases ks <;> simp [AR.charF_run, CT.isLeaf, AR.isLeaf, CT.kids, AR.kids]

theorem AR.keep_charF (f : Finset ℕ → ℕ) (S : Finset ℕ) (r : AR) :
    CT.keep S (AR.charF f r) = !(r.isLeaf && decide (r.S ⊆ S)) := by
  simp [CT.keep, AR.isLeaf_charF]

theorem AR.verts_charF_eq (f g : Finset ℕ → ℕ) : ∀ r : AR, CT.verts (AR.charF f r) = CT.verts (AR.charF g r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.charF_run, AR.charF_run]
    ext v
    rw [CT.mem_verts, CT.mem_verts]
    simp only [List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, (ih k hk) ▸ hv⟩
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, (ih k hk).symm ▸ hv⟩

theorem AR.key_char (f : Finset ℕ → ℕ) (S : Finset ℕ) (r : AR) :
    CT.key S r.char = CT.key S (AR.charF f r) := by
  unfold CT.key
  rw [AR.char_eq_charF, AR.verts_charF_eq Finset.card f]

/-! ## the sorting commutes with `charF` -/

theorem sortAR_charF (f : Finset ℕ → ℕ) (S : Finset ℕ) (l : List AR) :
    (sortAR S l).map (AR.charF f) = CT.sortKids S (l.map (AR.charF f)) := by
  unfold sortAR CT.sortKids
  apply List.map_mergeSort
  intro a _ b _
  simp only [AR.key_char f]

/-! ## the case analysis of `analyzeNode` -/

/-- The three cases of `analyzeNode`, as a function of the surviving kids. -/
def mkNode (S X : Finset ℕ) (junk : List RT) : List AR → AR
  | [] => .run S [⟨X, junk⟩] []
  | [k] => if k.S = S then .run S (⟨X, junk⟩ :: k.chain) k.kids else .run S [⟨X, junk⟩] [k]
  | a :: b :: t => .run S [⟨X, junk⟩] (sortAR S (a :: b :: t))

theorem typical_single (z : ℕ) : typical [z] = [z] := by simp [typical, push_nil]

theorem normF_charF (f : Finset ℕ → ℕ) (S X : Finset ℕ) (junk : List RT) :
    ∀ core : List AR, normF S [f X] (core.map (AR.charF f)) = (mkNode S X junk core).charF f := by
  intro core
  match core with
  | [] =>
    simp [normF_nil, mkNode, AR.charF_run, typical_single]
  | [k] =>
    rw [List.map_singleton, normF_single]
    obtain ⟨S', c, ks⟩ := k
    have e1 : (AR.charF f (.run S' c ks)).S = S' := by simp [AR.S_charF, AR.S]
    rw [e1]
    by_cases h : S' = S
    · subst h
      simp only [mkNode, AR.S, if_true, AR.chain, AR.kids, AR.charF_run, List.map_cons, CT.y, CT.kids]
      rw [← typical_append_typical_right [f X] (c.map (fun n => f n.bag))]
      rfl
    · simp [mkNode, AR.S, h, AR.charF_run, typical_single]
  | a :: b :: t =>
    rw [List.map_cons, List.map_cons, normF_ge2]
    simp only [mkNode, AR.charF_run, List.map_cons, List.map_nil, typical_single]
    rw [← List.map_cons, ← List.map_cons, sortAR_charF]

theorem analyzeL_eq (B : Finset ℕ) : ∀ ks : List RT, analyzeL B ks = ks.map (fun k => (k, analyze B k))
  | [] => rfl
  | k :: ks => by simp [analyzeL, analyzeL_eq B ks]

theorem analyze_node (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) = analyzeNode B X (ks.map (fun k => (k, analyze B k))) := by
  simp [analyze, analyzeL_eq]

theorem analyzeNode_eq (B X : Finset ℕ) (kids : List (RT × AR)) :
    analyzeNode B X kids =
      mkNode (X ∩ B) X ((kids.filter (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B))).map Prod.fst)
        ((kids.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd) := by
  unfold analyzeNode
  dsimp only
  generalize ((kids.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd) = core
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩ <;> rfl

theorem filter_keep_map (f : Finset ℕ → ℕ) (S : Finset ℕ) :
    ∀ L : List (RT × AR), ((L.map (fun p => AR.charF f p.2)).filter (CT.keep S)) =
      ((L.filter (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ S)))).map Prod.snd).map (AR.charF f)
  | [] => rfl
  | p :: L => by
    simp only [List.map_cons, List.filter_cons, AR.keep_charF]
    split <;> simp [filter_keep_map f S L, *]

/-- **The characteristic of a profile is read off the analysis.** -/
theorem norm_profF (f : Finset ℕ → ℕ) (B : Finset ℕ) : ∀ t : RT, norm (RT.profF f B t) = (analyze B t).charF f := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [RT.profF_node, norm_node', analyze_node, analyzeNode_eq]
    have e1 : (ks.map (RT.profF f B)).map norm = ks.map (fun k => (analyze B k).charF f) := by
      rw [List.map_map]; exact List.map_congr_left (fun k hk => ih k hk)
    rw [e1]
    have e2 : ks.map (fun k => (analyze B k).charF f) =
        (ks.map (fun k => (k, analyze B k))).map (fun p => AR.charF f p.2) := by
      rw [List.map_map]; rfl
    rw [e2, filter_keep_map, normF_charF]

/-- `analyze` computes the characteristic (`RT.char`). -/
theorem char_eq_charF (B : Finset ℕ) (t : RT) : t.char B = (analyze B t).charF Finset.card := by
  unfold RT.char
  rw [RT.prof_eq_profF, norm_profF]

end Lax689794Proofs.Chars

end SourceModule13

-- Lax689794Proofs.Seq.RingSum
section SourceModule14

/-!
# The ring sum `a ⊕ b` (Def. 3.8) and Lemmas 3.12, 3.13, 3.14

`RingSum a b c` says `c ∈ a ⊕ b`: `c = a* + b*` for extensions `a* ∈ E(a)`, `b* ∈ E(b)` of the
same length.
-/

namespace Lax689794Proofs.Seq

/-- Entrywise sum of two sequences (of the same length). -/
abbrev zadd (a b : List ℕ) : List ℕ := List.zipWith (· + ·) a b

/-- `c ∈ a ⊕ b` (Def. 3.8). -/
def RingSum (a b c : List ℕ) : Prop :=
  ∃ a' b', Ext a a' ∧ Ext b b' ∧ a'.length = b'.length ∧ c = zadd a' b'

theorem RingSum.mk {a b a' b' : List ℕ} (h1 : Ext a a') (h2 : Ext b b')
    (h3 : a'.length = b'.length) : RingSum a b (zadd a' b') := ⟨a', b', h1, h2, h3, rfl⟩

/-- Common refinement of two extensions of two sequences of equal length, respecting the base
positions: after further repetition the two extensions have the same length and the sum is an
extension of the sum of the bases. -/
theorem ext_zip : ∀ {a b u v : List ℕ}, Ext a u → Ext b v → a.length = b.length →
    ∃ u' v', Ext u u' ∧ Ext v v' ∧ u'.length = v'.length ∧ Ext (zadd a b) (zadd u' v') := by
  intro a
  induction a with
  | nil =>
    intro b u v hu hv hl
    rw [ext_nil_iff] at hu; subst hu
    have : b = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    rw [ext_nil_iff] at hv; subst hv
    exact ⟨[], [], ext_nil_nil, ext_nil_nil, rfl, ext_nil_nil⟩
  | cons x a ih =>
    intro b u v hu hv hl
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨p, u0, rfl, hu0⟩ := ext_cons_iff.mp hu
      obtain ⟨q, v0, rfl, hv0⟩ := ext_cons_iff.mp hv
      obtain ⟨u0', v0', h1, h2, h3, h4⟩ := ih hu0 hv0 hl
      set N := (p + 1) * (q + 1) with hN
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpN : p + 1 ≤ N := by nlinarith
      have hqN : q + 1 ≤ N := by nlinarith
      refine ⟨List.replicate N x ++ u0', List.replicate N y ++ v0',
        Ext.append (ext_replicate (by omega) hpN) h1,
        Ext.append (ext_replicate (by omega) hqN) h2, by simp [h3], ?_⟩
      have hz : zadd (List.replicate N x ++ u0') (List.replicate N y ++ v0') =
          List.replicate N (x + y) ++ zadd u0' v0' := by
        unfold zadd
        rw [List.zipWith_append (by simp)]
        simp
      rw [hz]
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [hN']
      unfold zadd
      rw [List.zipWith_cons_cons]
      exact ext_cons_iff.mpr ⟨N', zadd u0' v0', by simp, h4⟩

/-- **Lemma 3.13**. -/
theorem RingSum.dom_of_dom {a b a₀ b₀ : List ℕ} (hab : a.length = b.length)
    (ha : Dom a₀ a) (hb : Dom b₀ b) : ∃ y₀, RingSum a₀ b₀ y₀ ∧ Dom y₀ (zadd a b) := by
  obtain ⟨a0', a', h1, h2, h3⟩ := ha
  obtain ⟨b0', b', h4, h5, h6⟩ := hb
  obtain ⟨u', v', hu, hv, hlen, hz⟩ := ext_zip h2 h5 hab
  obtain ⟨x, hx, hxu⟩ := ext_lift hu h3
  obtain ⟨z, hz', hzv⟩ := ext_lift hv h6
  have hlx : x.length = z.length := by
    rw [LeSeq.length_eq hxu, LeSeq.length_eq hzv, hlen]
  refine ⟨zadd x z, ⟨x, z, h1.trans hx, h4.trans hz', hlx, rfl⟩, ?_⟩
  exact ⟨zadd x z, zadd u' v', Ext.refl _, hz, LeSeq.zipWith_add hxu hzv⟩

/-- **Lemma 3.14**: every element of `a ⊕ b` dominates an element of `τ(a) ⊕ τ(b)`. -/
theorem RingSum.dom_typical {a b c : List ℕ} (h : RingSum a b c) :
    ∃ c', RingSum (typical a) (typical b) c' ∧ Dom c' c := by
  obtain ⟨a', b', ha', hb', hl, rfl⟩ := h
  obtain ⟨y₀, hy, hd⟩ := RingSum.dom_of_dom (a := a') (b := b') (a₀ := typical a') (b₀ := typical b')
    hl (domEquiv_typical a').1 (domEquiv_typical b').1
  rw [ha'.typical, hb'.typical] at hy
  exact ⟨y₀, hy, hd⟩

end Lax689794Proofs.Seq

end SourceModule14

-- Lax689794Proofs.Seq.RingTyp
section SourceModule15

/-!
# Lattice paths and the computable ring sum (Lemma 3.15, `ringTyp`)

`pathSums a b` is the finite set of sums along the monotone lattice paths
`(0,0) → (|a|-1,|b|-1)` with steps `(1,0)`, `(0,1)`, `(1,1)` (Althaus–Ziegler, P5).  Every
element of `a ⊕ b` can be shortened (removing repeated pairs) to a path sum without changing the
typical sequence: this is Lemma 3.15, and gives the computable `ringTyp`.
-/

namespace Lax689794Proofs.Seq

/-- Sums along monotone lattice paths. -/
def pathSums : List ℕ → List ℕ → Finset (List ℕ)
  | [], _ => ∅
  | _ :: _, [] => ∅
  | x :: a, y :: b =>
    (if a = [] ∧ b = [] then {[x + y]} else ∅) ∪
      (pathSums a (y :: b) ∪ pathSums (x :: a) b ∪ pathSums a b).image (List.cons (x + y))
termination_by l1 l2 => l1.length + l2.length

theorem pathSums_cons_cons (x y : ℕ) (a b : List ℕ) :
    pathSums (x :: a) (y :: b) =
      (if a = [] ∧ b = [] then {[x + y]} else ∅) ∪
      (pathSums a (y :: b) ∪ pathSums (x :: a) b ∪ pathSums a b).image (List.cons (x + y)) := by
  rw [pathSums]

@[simp] theorem pathSums_nil_left (b : List ℕ) : pathSums [] b = ∅ := by
  rw [pathSums]

@[simp] theorem pathSums_nil_right (a : List ℕ) : pathSums a [] = ∅ := by
  cases a <;> simp [pathSums]

theorem mem_pathSums_cons_cons {x y : ℕ} {a b c : List ℕ} :
    c ∈ pathSums (x :: a) (y :: b) ↔
      (a = [] ∧ b = [] ∧ c = [x + y]) ∨
      ∃ p, (p ∈ pathSums a (y :: b) ∨ p ∈ pathSums (x :: a) b ∨ p ∈ pathSums a b) ∧
        c = (x + y) :: p := by
  rw [pathSums_cons_cons]
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    · split_ifs at h with hc
      · simp at h; exact Or.inl ⟨hc.1, hc.2, h⟩
      · simp at h
    · exact Or.inr ⟨p, by tauto, rfl⟩
  · rintro (⟨h1, h2, rfl⟩ | ⟨p, hp, rfl⟩)
    · left; rw [if_pos ⟨h1, h2⟩]; simp
    · right; exact ⟨p, by tauto, rfl⟩

/-- Every path sum is an element of `a ⊕ b` of length at most `|a| + |b| - 1`. -/
theorem pathSums_sound : ∀ (n : ℕ) (a b c : List ℕ), a.length + b.length = n →
    c ∈ pathSums a b → RingSum a b c ∧ c.length + 1 ≤ a.length + b.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn hc
    cases a with
    | nil => simp at hc
    | cons x a =>
      cases b with
      | nil => simp at hc
      | cons y b =>
        simp only [List.length_cons] at hn ⊢
        rcases mem_pathSums_cons_cons.mp hc with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨⟨[x], [y], Ext.refl _, Ext.refl _, rfl, rfl⟩, by simp⟩
        · rcases hp with hp | hp | hp
          · obtain ⟨⟨a', b', h1, h2, h3, rfl⟩, hl⟩ := ih (a.length + (y :: b).length)
              (by simp; omega) a (y :: b) p rfl hp
            refine ⟨⟨x :: a', y :: b', ext_cons_cons.mpr ⟨rfl, Or.inr h1⟩,
              ext_cons_cons.mpr ⟨rfl, Or.inl h2⟩, by simp [h3], by simp⟩, ?_⟩
            simp at hl ⊢; omega
          · obtain ⟨⟨a', b', h1, h2, h3, rfl⟩, hl⟩ := ih ((x :: a).length + b.length)
              (by simp; omega) (x :: a) b p rfl hp
            refine ⟨⟨x :: a', y :: b', ext_cons_cons.mpr ⟨rfl, Or.inl h1⟩,
              ext_cons_cons.mpr ⟨rfl, Or.inr h2⟩, by simp [h3], by simp⟩, ?_⟩
            simp at hl ⊢; omega
          · obtain ⟨⟨a', b', h1, h2, h3, rfl⟩, hl⟩ := ih (a.length + b.length)
              (by omega) a b p rfl hp
            refine ⟨⟨x :: a', y :: b', ext_cons_cons.mpr ⟨rfl, Or.inr h1⟩,
              ext_cons_cons.mpr ⟨rfl, Or.inr h2⟩, by simp [h3], by simp⟩, ?_⟩
            simp at hl ⊢; omega

theorem head_of_mem_pathSums {x y : ℕ} {a b c : List ℕ} (h : c ∈ pathSums (x :: a) (y :: b)) :
    ∃ p, c = (x + y) :: p := by
  rcases mem_pathSums_cons_cons.mp h with ⟨_, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact ⟨[], rfl⟩
  · exact ⟨p, rfl⟩

/-- Every extension pair is, after removing repeated pairs, a lattice path. -/
theorem pathSums_complete : ∀ (a₁ : List ℕ) {a b b₁ : List ℕ}, Ext a a₁ → Ext b b₁ →
    a₁.length = b₁.length → a ≠ [] →
    ∃ c', c' ∈ pathSums a b ∧ Ext c' (zadd a₁ b₁) := by
  intro a₁
  induction a₁ with
  | nil =>
    intro a b b₁ h1 h2 h3 ha
    rw [ext_nil_right] at h1; exact absurd h1 ha
  | cons x1 a₁ ih =>
    intro a b b₁ h1 h2 h3 ha
    cases b₁ with
    | nil => simp at h3
    | cons y1 b₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h3
      cases a with
      | nil => exact absurd rfl ha
      | cons x a0 =>
        cases b with
        | nil => exact absurd h2 (by simp)
        | cons y b0 =>
          obtain ⟨rfl, h1'⟩ := ext_cons_cons.mp h1
          obtain ⟨rfl, h2'⟩ := ext_cons_cons.mp h2
          have hz : zadd (x1 :: a₁) (y1 :: b₁) = (x1 + y1) :: zadd a₁ b₁ := rfl
          rw [hz]
          rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
          · -- stay, stay
            obtain ⟨c', hc', he⟩ := ih h1' h2' h3 (by simp)
            obtain ⟨p, rfl⟩ := head_of_mem_pathSums hc'
            exact ⟨_, hc', ext_cons_cons.mpr ⟨rfl, Or.inl he⟩⟩
          · -- stay in a, move in b
            obtain ⟨c', hc', he⟩ := ih h1' h2' h3 (by simp)
            exact ⟨(x1 + y1) :: c',
              mem_pathSums_cons_cons.mpr (Or.inr ⟨c', Or.inr (Or.inl hc'), rfl⟩),
              ext_cons_cons.mpr ⟨rfl, Or.inr he⟩⟩
          · -- move in a, stay in b
            have ha0 : a0 ≠ [] := by
              rintro rfl
              rw [ext_nil_iff] at h1'; subst h1'
              have : b₁ = [] := List.length_eq_zero_iff.mp (by simpa using h3.symm)
              subst this
              exact absurd h2' (by simp)
            obtain ⟨c', hc', he⟩ := ih h1' h2' h3 ha0
            exact ⟨(x1 + y1) :: c',
              mem_pathSums_cons_cons.mpr (Or.inr ⟨c', Or.inl hc', rfl⟩),
              ext_cons_cons.mpr ⟨rfl, Or.inr he⟩⟩
          · -- move in both
            by_cases ha0 : a0 = []
            · subst ha0
              rw [ext_nil_iff] at h1'; subst h1'
              have : b₁ = [] := List.length_eq_zero_iff.mp (by simpa using h3.symm)
              subst this
              rw [ext_nil_right] at h2'; subst h2'
              exact ⟨[x1 + y1], mem_pathSums_cons_cons.mpr (Or.inl ⟨rfl, rfl, rfl⟩), Ext.refl _⟩
            · obtain ⟨c', hc', he⟩ := ih h1' h2' h3 ha0
              exact ⟨(x1 + y1) :: c',
                mem_pathSums_cons_cons.mpr (Or.inr ⟨c', Or.inr (Or.inr hc'), rfl⟩),
                ext_cons_cons.mpr ⟨rfl, Or.inr he⟩⟩

/-- **Lemma 3.15**: an element `c ∈ a ⊕ b` has a representative `c' ∈ a ⊕ b` with the same
typical sequence and `l(c') ≤ l(a) + l(b) - 1` (in fact a lattice-path sum). -/
theorem RingSum.short {a b c : List ℕ} (h : RingSum a b c) (ha : a ≠ []) :
    ∃ c', c' ∈ pathSums a b ∧ RingSum a b c' ∧ typical c' = typical c ∧
      c'.length + 1 ≤ a.length + b.length ∧ Ext c' c := by
  obtain ⟨a', b', h1, h2, h3, rfl⟩ := h
  obtain ⟨c', hc', he⟩ := pathSums_complete a' h1 h2 h3 ha
  obtain ⟨hr, hl⟩ := pathSums_sound _ a b c' rfl hc'
  exact ⟨c', hc', hr, (he.typical).symm, hl, he⟩

/-- The typical sequences of the ring sum, as a computable finite set. -/
def ringTyp (a b : List ℕ) : Finset (List ℕ) := (pathSums a b).image typical

theorem mem_ringTyp {a b c : List ℕ} (ha : a ≠ []) :
    c ∈ ringTyp a b ↔ ∃ c', RingSum a b c' ∧ typical c' = c := by
  unfold ringTyp
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c', (pathSums_sound _ a b c' rfl hc').1, rfl⟩
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨c'', hc'', -, hty, -⟩ := RingSum.short hc' ha
    exact ⟨c'', hc'', hty⟩

/-- ... and conversely every element of `ringTyp (τ a) (τ b)` is dominated by an element of
`ringTyp a b`. -/
theorem ringTyp_cover_right {a b c' : List ℕ} (ha : a ≠ []) (hc : c' ∈ ringTyp (typical a) (typical b)) :
    ∃ c ∈ ringTyp a b, Dom c c' := by
  obtain ⟨c0, ⟨x, y, hx, hy, hl, rfl⟩, rfl⟩ := (mem_ringTyp (typical_ne_nil ha)).mp hc
  have h1 : Dom a x := ((above_typical a).dom).trans (domEquiv_of_ext hx).2
  have h2 : Dom b y := ((above_typical b).dom).trans (domEquiv_of_ext hy).2
  obtain ⟨y₀, hy₀, hd⟩ := RingSum.dom_of_dom hl h1 h2
  exact ⟨typical y₀, (mem_ringTyp ha).mpr ⟨y₀, hy₀, rfl⟩, dom_typical_iff.mp hd⟩

end Lax689794Proofs.Seq

end SourceModule15

-- Lax689794Proofs.Chars.Lattice
section SourceModule16

/-!
# The lattice dynamic programme `latticeStates` (C3, part 2)

`latticeStates a b` is the state list of the final cell of the DP of `Chars/Defs.lean`: one state per typical ring
sum, with one witnessing lattice path (reversed).  We prove

* `latticeStates_sound / _complete / _nodup`;
* `mem_ringTypList` (the DP computes `ringTyp`);
* `findPath_spec`, `findPath_complete`.

The proof is by a semantic invariant `Cell a b i j C` on the state lists of the cell `(i,j)`; `cell_step` (one
cell), `rowCells_ok` (one row) and `latticeRows_ok` (the rows) establish it.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq CT

/-- A monotone lattice path from `(0,0)` to `(|a|-1,|b|-1)` (steps `(1,0)`, `(0,1)`, `(1,1)`). -/
def IsLatticePath (a b : List ℕ) (P : List (ℕ × ℕ)) : Prop :=
  P.head? = some (0, 0) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
    P.IsChain (fun p q => (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
      (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1))

/-- The sums along a path. -/
def pathSum (a b : List ℕ) (P : List (ℕ × ℕ)) : List ℕ := P.map (fun p => a.getD p.1 0 + b.getD p.2 0)

/-- One lattice step. -/
def LStep (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

/-- A lattice path from `(0,0)` to `(i,j)`. -/
def PathTo (i j : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  P.head? = some (0, 0) ∧ P.getLast? = some (i, j) ∧ P.IsChain LStep

theorem PathTo.snoc {i j : ℕ} {P : List (ℕ × ℕ)} (h : PathTo i j P) {q : ℕ × ℕ} (hq : LStep (i, j) q) :
    PathTo q.1 q.2 (P ++ [q]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by simp, ?_⟩
  · rcases P with _ | ⟨p, P⟩
    · simp at h1
    · simpa using h1
  · rw [List.isChain_append]
    refine ⟨h3, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [h2] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    exact hq

theorem pathTo_zero : PathTo 0 0 [(0, 0)] := ⟨rfl, rfl, List.isChain_singleton _⟩

theorem PathTo.split {i j : ℕ} {P : List (ℕ × ℕ)} (h : PathTo i j P) :
    (i = 0 ∧ j = 0 ∧ P = [(0, 0)]) ∨
    ∃ P' p, P = P' ++ [(i, j)] ∧ PathTo p.1 p.2 P' ∧ LStep p (i, j) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat P with rfl | ⟨P', x, rfl⟩
  · simp at h1
  · simp only [List.concat_eq_append] at h1 h2 h3 ⊢
    have hx : x = (i, j) := by simpa using h2
    subst hx
    rcases P' with _ | ⟨p, P''⟩
    · simp at h1
      obtain ⟨rfl, rfl⟩ := h1
      left; exact ⟨rfl, rfl, rfl⟩
    · right
      have hc := (List.isChain_append.1 h3)
      have hl : (p :: P'').getLast? = some ((p :: P'').getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      refine ⟨p :: P'', (p :: P'').getLast (by simp), rfl, ⟨by simpa using h1, ?_, hc.1⟩, ?_⟩
      · rw [hl]
      · exact hc.2.2 _ (by rw [hl]; rfl) _ (by simp)

/-! ## the cell invariant -/

/-- Semantic description of the state list `C` of the cell `(i,j)`. -/
def Cell (a b : List ℕ) (i j : ℕ) (C : List LState) : Prop :=
  (∀ s ∈ C, PathTo i j s.2.reverse ∧ s.1 = typical (pathSum a b s.2.reverse)) ∧
  (∀ P, PathTo i j P → ∃ s ∈ C, s.1 = typical (pathSum a b P)) ∧
  (C.map Prod.fst).Nodup

def UpOk (a b : List ℕ) (i j : ℕ) (up : List LState) : Prop :=
  (i = 0 → up = []) ∧ ∀ i', i = i' + 1 → Cell a b i' j up

def LeftOk (a b : List ℕ) (i j : ℕ) (left : List LState) : Prop :=
  (j = 0 → left = []) ∧ ∀ j', j = j' + 1 → Cell a b i j' left

def DiagOk (a b : List ℕ) (i j : ℕ) (diag : List LState) : Prop :=
  (i = 0 ∧ j = 0 → diag = [([], [])]) ∧ ((i = 0 ∨ j = 0) → ¬ (i = 0 ∧ j = 0) → diag = []) ∧
    ∀ i' j', i = i' + 1 → j = j' + 1 → Cell a b i' j' diag

/-! ## `dedupKey` -/

theorem dedup_fold (l : List LState) :
    ∀ acc : List LState, (acc.map Prod.fst).Nodup →
      ((l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc).map
          Prod.fst).Nodup ∧
      (∀ s ∈ l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc,
          s ∈ acc ∨ s ∈ l) ∧
      (∀ s ∈ acc ++ l, ∃ s' ∈ l.foldl
          (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc, s'.1 = s.1) := by
  induction l with
  | nil =>
    intro acc h
    refine ⟨h, fun s hs => Or.inl hs, fun s hs => ⟨s, ?_, rfl⟩⟩
    simpa using hs
  | cons s l ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun t => decide (t.1 = s.1)) = true
    · rw [if_pos hany]
      obtain ⟨h1, h2, h3⟩ := ih acc hacc
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2 x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨t, ht, ht'⟩ := List.any_eq_true.1 hany
            obtain ⟨s', hs', e⟩ := h3 t (List.mem_append_left _ ht)
            exact ⟨s', hs', by rw [e]; simpa using ht'⟩
          · exact h3 x (List.mem_append_right _ hx)
    · rw [if_neg hany]
      have hnd : ((acc ++ [s]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hacc, by rw [List.map_singleton]; exact List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.map_singleton, List.mem_singleton] at hy
        subst hy
        intro hxy
        apply hany
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact List.any_eq_true.2 ⟨t, ht, by simpa using hxy⟩
      obtain ⟨h1, h2, h3⟩ := ih (acc ++ [s]) hnd
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h2 x hx with h | h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp at h; simp [h])
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ (List.mem_append_left _ hx))
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact h3 x (List.mem_append_left _ (List.mem_append_right _ (by simp)))
          · exact h3 x (List.mem_append_right _ hx)

theorem dedupKey_nodup (l : List LState) : ((dedupKey l).map Prod.fst).Nodup :=
  (dedup_fold l [] (by simp)).1

theorem dedupKey_sub {l : List LState} {s : LState} (h : s ∈ dedupKey l) : s ∈ l := by
  rcases (dedup_fold l [] (by simp)).2.1 s h with h | h
  · simp at h
  · exact h

theorem dedupKey_cover {l : List LState} {s : LState} (h : s ∈ l) : ∃ s' ∈ dedupKey l, s'.1 = s.1 :=
  (dedup_fold l [] (by simp)).2.2 s (by simpa using h)

/-! ## `typical` along paths -/

theorem typical_snoc (l : List ℕ) (z : ℕ) : typical (l ++ [z]) = push (typical l) z := by
  simp [typical, List.foldl_append]

theorem pathSum_snoc (a b : List ℕ) (P : List (ℕ × ℕ)) (i j : ℕ) :
    pathSum a b (P ++ [(i, j)]) = pathSum a b P ++ [a.getD i 0 + b.getD j 0] := by
  simp [pathSum]

theorem typical_pathSum_snoc (a b : List ℕ) (P : List (ℕ × ℕ)) (i j : ℕ) :
    typical (pathSum a b (P ++ [(i, j)])) = push (typical (pathSum a b P)) (a.getD i 0 + b.getD j 0) := by
  rw [pathSum_snoc, typical_snoc]

/-! ## one cell -/

theorem mem_cellOf {i j z : ℕ} {up left diag : List LState} {s : LState}
    (h : s ∈ cellOf i j z up left diag) :
    ∃ t ∈ up ++ left ++ diag, s = (push t.1 z, (i, j) :: t.2) := by
  unfold cellOf at h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (dedupKey_sub h)
  exact ⟨t, ht, rfl⟩

theorem cell_step {a b : List ℕ} {i j : ℕ} {up left diag : List LState}
    (hup : UpOk a b i j up) (hleft : LeftOk a b i j left) (hdiag : DiagOk a b i j diag) :
    Cell a b i j (cellOf i j (a.getD i 0 + b.getD j 0) up left diag) := by
  set z := a.getD i 0 + b.getD j 0 with hz
  refine ⟨?_, ?_, dedupKey_nodup _⟩
  · -- soundness
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_cellOf hs
    have hrev : ((push t.1 z, (i, j) :: t.2) : LState).2.reverse = t.2.reverse ++ [(i, j)] := by simp
    have hty : ∀ P : List (ℕ × ℕ), t.1 = typical (pathSum a b P) → P = t.2.reverse →
        (push t.1 z, (i, j) :: t.2).1 = typical (pathSum a b (t.2.reverse ++ [(i, j)])) := by
      intro P hP hPe
      subst hPe
      simp only
      rw [typical_pathSum_snoc, ← hP]
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · -- up
        have hi : i ≠ 0 := by
          intro h0; rw [hup.1 h0] at ht; simp at ht
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        obtain ⟨hp, hs⟩ := (hup.2 i' rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inl ⟨rfl, rfl⟩), hty _ hs rfl⟩
      · -- left
        have hj : j ≠ 0 := by
          intro h0; rw [hleft.1 h0] at ht; simp at ht
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        obtain ⟨hp, hs⟩ := (hleft.2 j' rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inr (Or.inl ⟨rfl, rfl⟩)), hty _ hs rfl⟩
    · -- diag
      by_cases h00 : i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := h00
        rw [hdiag.1 ⟨rfl, rfl⟩] at ht
        simp only [List.mem_singleton] at ht
        subst ht
        rw [hrev]
        refine ⟨by simpa using pathTo_zero, ?_⟩
        simp [typical, pathSum, push_nil, hz]
      · have hne : ¬ (i = 0 ∨ j = 0) := by
          intro h0; rw [hdiag.2.1 h0 h00] at ht; simp at ht
        push Not at hne
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.1
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne.2
        obtain ⟨hp, hs⟩ := (hdiag.2.2 i' j' rfl rfl).1 t ht
        rw [hrev]
        exact ⟨hp.snoc (Or.inr (Or.inr ⟨rfl, rfl⟩)), hty _ hs rfl⟩
  · -- completeness
    intro P hP
    have hcover : ∀ (P' : List (ℕ × ℕ)) (t : LState), t ∈ up ++ left ++ diag →
        t.1 = typical (pathSum a b P') →
        ∃ s ∈ cellOf i j z up left diag, s.1 = typical (pathSum a b (P' ++ [(i, j)])) := by
      intro P' t ht htt
      have hmem : ((push t.1 z, (i, j) :: t.2) : LState) ∈
          (up ++ left ++ diag).map (fun s => (push s.1 z, (i, j) :: s.2)) := List.mem_map.2 ⟨t, ht, rfl⟩
      obtain ⟨s', hs', e⟩ := dedupKey_cover hmem
      refine ⟨s', hs', ?_⟩
      rw [e]
      simp only
      rw [typical_pathSum_snoc, ← htt]
    rcases hP.split with ⟨rfl, rfl, rfl⟩ | ⟨P', p, rfl, hp, hstep⟩
    · have hd := hdiag.1 ⟨rfl, rfl⟩
      have hmem : (([], []) : LState) ∈ up ++ left ++ diag := by rw [hd]; simp
      obtain ⟨s, hs, e⟩ := hcover [] _ hmem (by simp [typical, pathSum])
      exact ⟨s, hs, by simpa using e⟩
    · obtain ⟨p1, p2⟩ := p
      simp only at hp
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hup.2 p1 rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_left _ (List.mem_append_left _ hs)) e
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hleft.2 p2 rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_left _ (List.mem_append_right _ hs)) e
      · simp only at h1 h2
        subst h1; subst h2
        obtain ⟨s, hs, e⟩ := (hdiag.2.2 p1 p2 rfl rfl).2.1 P' hp
        exact hcover P' s (List.mem_append_right _ hs) e

/-! ## rows -/

theorem tail_getD (ups : List (List LState)) (m : ℕ) : ups.tail.getD m [] = ups.getD (m + 1) [] := by
  cases ups <;> simp

theorem headD_eq (ups : List (List LState)) : ups.headD [] = ups.getD 0 [] := by
  cases ups <;> simp

theorem rowCells_ok (a b : List ℕ) (i : ℕ) : ∀ (bl : List ℕ) (j : ℕ) (ups : List (List LState))
    (diag left : List LState), bl = b.drop j →
    (∀ m, m < bl.length → UpOk a b i (j + m) (ups.getD m [])) → DiagOk a b i j diag → LeftOk a b i j left →
    (rowCells i (a.getD i 0) bl j ups diag left).length = bl.length ∧
    ∀ m, m < bl.length → Cell a b i (j + m) ((rowCells i (a.getD i 0) bl j ups diag left).getD m []) := by
  intro bl
  induction bl with
  | nil => intro j ups diag left _ _ _ _; simp [rowCells]
  | cons y rest ih =>
    intro j ups diag left hbl hup hdiag hleft
    have hj : b.getD j 0 = y := by
      have : (b.drop j)[0]? = some y := by rw [← hbl]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hrest : rest = b.drop (j + 1) := by
      have h1 : (b.drop j).drop 1 = rest := by rw [← hbl]; rfl
      rw [List.drop_drop] at h1
      rw [← h1, Nat.add_comm]
    have hc : Cell a b i j (cellOf i j (a.getD i 0 + y) (ups.headD []) left diag) := by
      have := cell_step (a := a) (b := b) (i := i) (j := j) (up := ups.headD []) (left := left) (diag := diag)
        (by rw [headD_eq]; simpa using hup 0 (by simp)) hleft hdiag
      rwa [hj] at this
    have hrec := ih (j + 1) ups.tail (ups.headD []) (cellOf i j (a.getD i 0 + y) (ups.headD []) left diag) hrest
      (by
        intro m hm
        rw [tail_getD]
        have := hup (m + 1) (by simpa using hm)
        rwa [show j + (m + 1) = j + 1 + m by omega] at this)
      (by
        have h0 : UpOk a b i j (ups.getD 0 []) := by simpa using hup 0 (by simp)
        rw [headD_eq]
        refine ⟨by rintro ⟨_, h⟩; omega, fun h1 h2 => ?_, fun i' j' hi hj' => ?_⟩
        · rcases h1 with h1 | h1
          · exact h0.1 h1
          · omega
        · have := h0.2 i' hi
          have hjj : j = j' := by omega
          subst hjj; exact this)
      (by
        refine ⟨fun h => by omega, fun j' hj' => ?_⟩
        have : j' = j := by omega
        subst this; exact hc)
    simp only [rowCells]
    refine ⟨by rw [List.length_cons, List.length_cons, hrec.1], fun m hm => ?_⟩
    cases m with
    | zero => simpa using hc
    | succ m =>
      have := hrec.2 m (by simpa using hm)
      rw [show j + (m + 1) = j + 1 + m by omega]
      simpa using this

theorem latticeRows_ok (a b : List ℕ) : ∀ (al : List ℕ) (i : ℕ) (prev : List (List LState)),
    al = a.drop i → al ≠ [] → (∀ m, m < b.length → UpOk a b i m (prev.getD m [])) →
    (latticeRows b i al prev).length = b.length ∧
    ∀ m, m < b.length → Cell a b (a.length - 1) m ((latticeRows b i al prev).getD m []) := by
  intro al
  induction al with
  | nil => intro i prev _ h; exact absurd rfl h
  | cons x al' ih =>
    intro i prev hal _ hup
    have hi : i < a.length := by
      by_contra hcon
      rw [List.drop_of_length_le (by omega)] at hal
      exact absurd hal (by simp)
    have hx : a.getD i 0 = x := by
      have : (a.drop i)[0]? = some x := by rw [← hal]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at this
      simp [List.getD_eq_getElem?_getD, this]
    have hal' : al' = a.drop (i + 1) := by
      have h1 : (a.drop i).drop 1 = al' := by rw [← hal]; rfl
      rw [List.drop_drop] at h1
      rw [← h1, Nat.add_comm]
    have hrow := rowCells_ok a b i b 0 prev (if i = 0 then [([], [])] else []) [] (by simp)
      (by simpa using hup)
      ⟨fun h => by simp [h.1], fun h1 h2 => by
          rcases h1 with h1 | h1
          · exact absurd ⟨h1, rfl⟩ h2
          · have hne : i ≠ 0 := fun h => h2 ⟨h, rfl⟩
            simp [hne], fun i' j' _ h => by omega⟩
      ⟨fun _ => rfl, fun j' h => by omega⟩
    rw [hx] at hrow
    simp only [latticeRows]
    by_cases hnil : al' = []
    · subst hnil
      have : a.length = i + 1 := by
        have h1 : a.drop (i + 1) = [] := hal'.symm
        rw [List.drop_eq_nil_iff] at h1
        omega
      simp only [latticeRows]
      refine ⟨hrow.1, fun m hm => ?_⟩
      have e : a.length - 1 = i := by omega
      rw [e]
      simpa using hrow.2 m hm
    · exact ih (i + 1) _ hal' hnil (by
        intro m hm
        refine ⟨fun h => by omega, fun i' hi' => ?_⟩
        have : i' = i := by omega
        subst this
        simpa using hrow.2 m hm)

/-! ## the final cell -/

theorem latticeStates_cell {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    Cell a b (a.length - 1) (b.length - 1) (latticeStates a b) := by
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
  have hrows := latticeRows_ok (x :: a') (y :: b') (x :: a') 0 [] (by simp) (by simp)
    (by intro m hm; exact ⟨fun _ => by simp, fun i' h => by omega⟩)
  have : latticeStates (x :: a') (y :: b') =
      (latticeRows (y :: b') 0 (x :: a') []).getD ((y :: b').length - 1) [] := by
    show (latticeRows (y :: b') 0 (x :: a') []).getLast?.getD [] = _
    rw [List.getLast?_eq_getElem?, hrows.1, List.getD_eq_getElem?_getD]
  rw [this]
  exact hrows.2 _ (by simp)

@[simp] theorem latticeStates_nil_left (b : List ℕ) : latticeStates [] b = [] := by
  simp [latticeStates]

@[simp] theorem latticeStates_nil_right (a : List ℕ) : latticeStates a [] = [] := by
  cases a <;> simp [latticeStates]

/-- **NEW** soundness of `latticeStates`: every state is `τ` of the sums along its recorded path (reversed). -/
theorem latticeStates_sound {a b : List ℕ} {s : LState} (h : s ∈ latticeStates a b) :
    IsLatticePath a b s.2.reverse ∧ s.1 = typical (pathSum a b s.2.reverse) := by
  have ha : a ≠ [] := by rintro rfl; simp at h
  have hb : b ≠ [] := by rintro rfl; simp at h
  exact (latticeStates_cell ha hb).1 s h

/-- **NEW** completeness of `latticeStates`: the `τ` of the sums along every lattice path is a state. -/
theorem latticeStates_complete {a b : List ℕ} {P : List (ℕ × ℕ)} (hP : IsLatticePath a b P) (ha : a ≠ [])
    (hb : b ≠ []) : ∃ s ∈ latticeStates a b, s.1 = typical (pathSum a b P) :=
  (latticeStates_cell ha hb).2.1 P hP

/-! ## `findPath` -/

/-- **NEW** `findPath` returns a lattice path whose `τ`-sum (minus `|S|`) is dominated by `want`. -/
theorem findPath_spec {sa sb : List ℕ} {c : ℕ} {want : List ℕ} {Q : List (ℕ × ℕ)}
    (h : findPath sa sb c want = some Q) :
    IsLatticePath sa sb Q ∧ Dom ((typical (pathSum sa sb Q)).map (· - c)) want := by
  unfold findPath at h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some hs
  have hpred := List.find?_some hs
  obtain ⟨hpath, hty⟩ := latticeStates_sound hmem
  refine ⟨hpath, ?_⟩
  rw [← hty]
  exact dom_iff_domB.2 hpred

/-- **NEW** `findPath` succeeds when some lattice path has a dominated `τ`-sum. -/
theorem findPath_complete {sa sb : List ℕ} {c : ℕ} {want : List ℕ} {Q : List (ℕ × ℕ)}
    (hQ : IsLatticePath sa sb Q) (hd : Dom ((typical (pathSum sa sb Q)).map (· - c)) want) (ha : sa ≠ [])
    (hb : sb ≠ []) : ∃ Q', findPath sa sb c want = some Q' := by
  obtain ⟨s, hs, e⟩ := latticeStates_complete hQ ha hb
  have hp : (fun s : LState => domB (s.1.map (· - c)) want) s = true := by
    show domB (s.1.map (· - c)) want = true
    rw [e]; exact dom_iff_domB.1 hd
  have hsome : ((latticeStates sa sb).find? (fun s => domB (s.1.map (· - c)) want)).isSome = true :=
    List.find?_isSome.2 ⟨s, hs, hp⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
  exact ⟨t.2.reverse, by unfold findPath; rw [ht]; rfl⟩

/-! ## lattice paths versus `pathSums` -/

theorem chain_le_last : ∀ (P : List (ℕ × ℕ)) (p : ℕ × ℕ), (p :: P).IsChain LStep →
    ∀ x ∈ (p :: P).getLast?, p.1 ≤ x.1 ∧ p.2 ≤ x.2 := by
  intro P
  induction P with
  | nil => intro p _ x hx; simp at hx; subst hx; exact ⟨le_rfl, le_rfl⟩
  | cons q P ih =>
    intro p hc x hx
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hx
    obtain ⟨h1, h2⟩ := ih q hc.2 x hx
    rcases hc.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

theorem mem_pathSums_of_path (a b : List ℕ) : ∀ (P : List (ℕ × ℕ)) (i j : ℕ),
    P.head? = some (i, j) → P.getLast? = some (a.length - 1, b.length - 1) → P.IsChain LStep →
    i < a.length → j < b.length → pathSum a b P ∈ pathSums (a.drop i) (b.drop j) := by
  intro P
  induction P with
  | nil => intro i j h; simp at h
  | cons p P ih =>
    intro i j h1 h2 h3 hi hj
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hgx : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hgy : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hgx' : a[i]?.getD 0 = a[i] := by simp [hi]
    have hgy' : b[j]?.getD 0 = b[j] := by simp [hj]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, mem_pathSums_cons_cons]
    cases P with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at h2
      left
      refine ⟨List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), ?_⟩
      simp [pathSum, hgx', hgy']
    | cons q P' =>
      rw [List.isChain_cons_cons] at h3
      rw [List.getLast?_cons_cons] at h2
      have hlast := chain_le_last P' q h3.2 _ (by rw [h2]; rfl)
      simp only at hlast
      have hq1 : q.1 < a.length := by omega
      have hq2 : q.2 < b.length := by omega
      have hIH := ih q.1 q.2 (by simp) h2 h3.2 hq1 hq2
      right
      have hps : pathSum a b ((i, j) :: q :: P') = (a[i] + b[j]) :: pathSum a b (q :: P') := by
        simp [pathSum, hgx', hgy']
      refine ⟨pathSum a b (q :: P'), ?_, hps⟩
      rcases h3.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · simp only at e1 e2
        rw [e1, e2] at hIH
        rw [List.drop_eq_getElem_cons hj] at hIH
        exact Or.inl hIH
      · simp only at e1 e2
        rw [e1, e2] at hIH
        rw [List.drop_eq_getElem_cons hi] at hIH
        exact Or.inr (Or.inl hIH)
      · simp only at e1 e2
        rw [e1, e2] at hIH
        exact Or.inr (Or.inr hIH)

theorem path_of_mem_pathSums (a b : List ℕ) : ∀ (n i j : ℕ) (c : List ℕ),
    (a.length - i) + (b.length - j) = n → i < a.length → j < b.length →
    c ∈ pathSums (a.drop i) (b.drop j) →
    ∃ P : List (ℕ × ℕ), P.head? = some (i, j) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
      P.IsChain LStep ∧ c = pathSum a b P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j c hn hi hj hc
    have hgx : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hgy : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hgx' : a[i]?.getD 0 = a[i] := by simp [hi]
    have hgy' : b[j]?.getD 0 = b[j] := by simp [hj]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, mem_pathSums_cons_cons] at hc
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨p, hp, rfl⟩
    · have h1' := List.drop_eq_nil_iff.1 h1
      have h2' := List.drop_eq_nil_iff.1 h2
      refine ⟨[(i, j)], rfl, ?_, List.isChain_singleton _, ?_⟩
      · simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq]; omega
      · simp [pathSum, hgx', hgy']
    · have hnext : ∀ i' j', i < a.length → j < b.length → (i' = i + 1 ∨ i' = i) → (j' = j + 1 ∨ j' = j) →
          (i' ≠ i ∨ j' ≠ j) → p ∈ pathSums (a.drop i') (b.drop j') →
          ∃ P : List (ℕ × ℕ), P.head? = some (i, j) ∧ P.getLast? = some (a.length - 1, b.length - 1) ∧
            P.IsChain LStep ∧ (a[i] + b[j]) :: p = pathSum a b P := by
        intro i' j' _ _ hi' hj' hne hpm
        have hi2 : i' < a.length := by
          by_contra hcon
          rw [List.drop_of_length_le (l := a) (i := i') (by omega)] at hpm
          simp at hpm
        have hj2 : j' < b.length := by
          by_contra hcon
          rw [List.drop_of_length_le (l := b) (i := j') (by omega)] at hpm
          simp at hpm
        obtain ⟨P', hh, hl, hch, rfl⟩ := ih ((a.length - i') + (b.length - j')) (by omega) i' j' p rfl hi2 hj2 hpm
        cases P' with
        | nil => simp at hh
        | cons q Q =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          refine ⟨(i, j) :: (i', j') :: Q, rfl, ?_, ?_, ?_⟩
          · rw [List.getLast?_cons_cons]; exact hl
          · rw [List.isChain_cons_cons]
            refine ⟨?_, hch⟩
            unfold LStep
            simp only
            omega
          · simp [pathSum, hgx', hgy']
      rcases hp with hp | hp | hp
      · rw [← List.drop_eq_getElem_cons hj] at hp
        exact hnext (i + 1) j hi hj (Or.inl rfl) (Or.inr rfl) (Or.inl (by omega)) hp
      · rw [← List.drop_eq_getElem_cons hi] at hp
        exact hnext i (j + 1) hi hj (Or.inr rfl) (Or.inl rfl) (Or.inr (by omega)) hp
      · exact hnext (i + 1) (j + 1) hi hj (Or.inl rfl) (Or.inl rfl) (Or.inl (by omega)) hp

theorem mem_pathSums_iff {a b c : List ℕ} (ha : a ≠ []) (hb : b ≠ []) :
    c ∈ pathSums a b ↔ ∃ P, IsLatticePath a b P ∧ c = pathSum a b P := by
  have hi : 0 < a.length := List.length_pos_iff.2 ha
  have hj : 0 < b.length := List.length_pos_iff.2 hb
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3, h4⟩ := path_of_mem_pathSums a b _ 0 0 c rfl hi hj (by simpa using h)
    exact ⟨P, ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨P, ⟨h1, h2, h3⟩, rfl⟩
    simpa using mem_pathSums_of_path a b P 0 0 h1 h2 h3 hi hj

/-- (BP3 `mem_ringTypList`) the lattice DP computes `ringTyp`. -/
theorem mem_ringTypList {a b d : List ℕ} : d ∈ ringTypList a b ↔ d ∈ ringTyp a b := by
  by_cases ha : a = []
  · subst ha; simp [ringTypList, ringTyp]
  by_cases hb : b = []
  · subst hb; simp [ringTypList, ringTyp]
  unfold ringTypList ringTyp
  simp only [List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hpath, hty⟩ := latticeStates_sound hs
    exact ⟨pathSum a b s.2.reverse, (mem_pathSums_iff ha hb).2 ⟨_, hpath, rfl⟩, hty.symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨P, hP, rfl⟩ := (mem_pathSums_iff ha hb).1 hc
    obtain ⟨s, hs, e⟩ := latticeStates_complete hP ha hb
    exact ⟨s, hs, e⟩

end Lax689794Proofs.Chars

end SourceModule16

-- Lax689794Proofs.Chars.JoinSeq
section SourceModule17

/-!
# Sequence-level content of the join (C3)

* `Ext.map`, `Dom.map_mono`, `Dom.exists_le`: small extra API on `Ext`/`Dom`;
* `join_seq`: the exact sum of two exact sequences (minus the label size) is dominated by an element of the run
  sequences produced by `joinC`, i.e. Lemma 3.14 in the form used by `char_join_dom`.
-/

namespace Lax689794Proofs.Seq

/-! ## `Ext`, `Dom` and monotone maps -/

theorem Ext.map' (g : ℕ → ℕ) : ∀ {a w : List ℕ}, Ext a w → Ext (a.map g) (w.map g) := by
  intro a
  induction a with
  | nil => intro w h; rw [ext_nil_iff] at h; subst h; exact ext_nil_nil
  | cons x a ih =>
    intro w h
    obtain ⟨p, u, rfl, hu⟩ := ext_cons_iff.1 h
    refine ext_cons_iff.2 ⟨p, u.map g, ?_, ih hu⟩
    simp [List.map_replicate]

theorem LeSeq.map_mono {g : ℕ → ℕ} (hg : ∀ x y, x ≤ y → g x ≤ g y) {a b : List ℕ} (h : LeSeq a b) :
    LeSeq (a.map g) (b.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hg _ _ hab) ih

theorem Dom.map_mono {g : ℕ → ℕ} (hg : ∀ x y, x ≤ y → g x ≤ g y) {a b : List ℕ} (h : Dom a b) :
    Dom (a.map g) (b.map g) := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  exact ⟨a'.map g, b'.map g, ha.map' g, hb.map' g, hle.map_mono hg⟩

theorem LeSeq.exists_le {a b : List ℕ} (h : LeSeq a b) : ∀ x ∈ a, ∃ y ∈ b, x ≤ y := by
  induction h with
  | nil => intro x hx; simp at hx
  | @cons p q as bs hpq _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨q, List.mem_cons_self, hpq⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem Dom.exists_le {a b : List ℕ} (h : Dom a b) {x : ℕ} (hx : x ∈ a) : ∃ y ∈ b, x ≤ y := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  obtain ⟨y, hy, hxy⟩ := hle.exists_le x ((ha.mem).2 hx)
  exact ⟨y, (hb.mem).1 hy, hxy⟩

theorem zadd_mem {e1 e2 : List ℕ} (hl : e1.length = e2.length) {w : ℕ} (hw : w ∈ zadd e1 e2) :
    ∃ x ∈ e1, ∃ y ∈ e2, w = x + y := by
  induction e1 generalizing e2 with
  | nil => simp [zadd] at hw
  | cons a e1 ih =>
    cases e2 with
    | nil => simp at hl
    | cons b e2 =>
      simp only [zadd, List.zipWith_cons_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := ih (by simpa using hl) hw
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, rfl⟩

end Lax689794Proofs.Seq

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq CT

/-! ## the join of two exact sequences -/

/-- Lemma 3.14 in the form used by the join: `e3 = e1 + e2 - s` is dominated by (the `s`-shift of) a typical ring sum
of `τ e1, τ e2`, and that shift is one of the run sequences that `joinC` produces. -/
theorem join_seq {e1 e2 : List ℕ} {s kmax : ℕ} (hl : e1.length = e2.length) (hne : e1 ≠ [])
    (h1 : ∀ x ∈ e1, s ≤ x) (hkm : ∀ x ∈ (zadd e1 e2).map (· - s), x ≤ kmax) :
    ∃ d ∈ (((ringTypList (typical e1) (typical e2)).map (fun d => d.map (· - s))).dedup.filter
        (fun d => d.all (· ≤ kmax))), Dom d (typical ((zadd e1 e2).map (· - s))) := by
  have hR : RingSum e1 e2 (zadd e1 e2) := RingSum.mk (Ext.refl _) (Ext.refl _) hl
  obtain ⟨c', hc', hdom⟩ := RingSum.dom_typical hR
  have hd0 : typical c' ∈ ringTyp (typical e1) (typical e2) :=
    (mem_ringTyp (typical_ne_nil hne)).2 ⟨c', hc', rfl⟩
  have hdom' : Dom (typical c') (typical (zadd e1 e2)) := dom_typical_iff.1 hdom
  have hge : ∀ x ∈ zadd e1 e2, s ≤ x := by
    intro x hx
    obtain ⟨p, hp, q, _, rfl⟩ := zadd_mem hl hx
    have := h1 p hp; omega
  refine ⟨(typical c').map (· - s), ?_, ?_⟩
  · rw [List.mem_filter, List.mem_dedup, List.mem_map]
    refine ⟨⟨typical c', mem_ringTypList.2 hd0, rfl⟩, ?_⟩
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w, hw, hzw⟩ := hdom'.exists_le hz
    have hw' := mem_of_mem_typical hw
    have := hkm (w - s) (List.mem_map.2 ⟨w, hw', rfl⟩)
    simpa using (by omega : z - s ≤ kmax)
  · rw [typical_map_sub _ s hge]
    exact hdom'.map_mono (fun x y h => Nat.sub_le_sub_right h s)

end Lax689794Proofs.Chars

end SourceModule17

-- Lax689794Proofs.Chars.Dom
section SourceModule20

/-!
# `DomC` is a preorder, and `domCB` decides it (work package C1)

`DomC a b` ("`a` is at least as good as `b`") = same shape, same labels, run-wise `Seq.Dom`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

mutual
theorem domCB_iff_aux_rec : ∀ (a b : CT), domCB a b = true ↔ DomC a b
  | node S y ks, node S' y' ks' => by
    simp only [domCB, DomC, Bool.and_eq_true, decide_eq_true_eq, ← dom_iff_domB, and_assoc]
    rw [domCBL_iff_aux_rec ks ks']
theorem domCBL_iff_aux_rec : ∀ (a b : List CT), domCBL a b = true ↔ DomCL a b
  | [], [] => by simp [domCBL, DomCL]
  | [], _ :: _ => by simp [domCBL, DomCL]
  | _ :: _, [] => by simp [domCBL, DomCL]
  | k :: ks, k' :: ks' => by
    simp only [domCBL, DomCL, Bool.and_eq_true]
    rw [domCB_iff_aux_rec k k', domCBL_iff_aux_rec ks ks']
end

end CT

end Lax689794Proofs.Chars

end SourceModule20

-- Lax689794Proofs.Chars.Join
section SourceModule21

/-!
# The exact join layer (C3): `char_join_dom` (Lemma 3.14) and `joinC_mono` (Lemma 3.13 per run)

* `AR.All P` — a predicate on the chains of every run of an analysis (a generic invariant carrier);
* `analyze_all` — chains are non-empty, every chain node of a run with label `S` has `bag ∩ B = S` and is a bag of
  the analysed tree;
* `joinC_charF` — for one analysis `r` and three size functions with `f₃ + |S| = f₁ + f₂` on the chains, the join of
  `charF f₁` and `charF f₂` contains an element dominating `charF f₃`;
* `char_join_dom`, `joinC_mono`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## invariants on analyses -/

mutual
/-- `P` holds of (label, chain) of every run. -/
def AR.All (P : Finset ℕ → List CNode → Prop) : AR → Prop
  | .run S c ks => P S c ∧ AR.AllL P ks
def AR.AllL (P : Finset ℕ → List CNode → Prop) : List AR → Prop
  | [] => True
  | k :: ks => AR.All P k ∧ AR.AllL P ks
end

theorem AR.allL_iff (P : Finset ℕ → List CNode → Prop) : ∀ ks : List AR, AR.AllL P ks ↔ ∀ k ∈ ks, AR.All P k
  | [] => by simp [AR.AllL]
  | k :: ks => by simp [AR.AllL, AR.allL_iff P ks]

theorem AR.all_run (P : Finset ℕ → List CNode → Prop) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.All P (.run S c ks) ↔ P S c ∧ ∀ k ∈ ks, AR.All P k := by
  simp [AR.All, AR.allL_iff]

theorem AR.All.mono {P Q : Finset ℕ → List CNode → Prop} (h : ∀ S c, P S c → Q S c) :
    ∀ r : AR, AR.All P r → AR.All Q r := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    rw [AR.all_run, AR.all_run]
    rintro ⟨h1, h2⟩
    exact ⟨h S c h1, fun k hk => ih k hk (h2 k hk)⟩

theorem AR.All.kid {P : Finset ℕ → List CNode → Prop} {r : AR} (h : AR.All P r) {k : AR} (hk : k ∈ r.kids) :
    AR.All P k := by
  cases r with
  | run S c ks => exact ((AR.all_run P S c ks).1 h).2 k hk

theorem AR.All.here {P : Finset ℕ → List CNode → Prop} {r : AR} (h : AR.All P r) : P r.S r.chain := by
  cases r with
  | run S c ks => exact ((AR.all_run P S c ks).1 h).1

theorem mkNode_all (P : Finset ℕ → List CNode → Prop) (S X : Finset ℕ) (junk : List RT) (core : List AR)
    (hcore : ∀ r ∈ core, AR.All P r) (hroot : P S [⟨X, junk⟩])
    (hmerge : ∀ k ∈ core, k.S = S → P k.S k.chain → P S (⟨X, junk⟩ :: k.chain)) : AR.All P (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, AR.all_run]
    exact ⟨hroot, by simp⟩
  · simp only [mkNode]
    have hk := hcore k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      have := hmerge (.run S' c ks) (by simp) rfl hk.here
      simp only [AR.S, AR.chain, AR.kids, if_true, AR.all_run] at this ⊢
      exact ⟨this, fun k' hk' => hk.kid hk'⟩
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, AR.all_run]
      exact ⟨hroot, by simpa using hk⟩
  · simp only [mkNode, AR.all_run]
    refine ⟨hroot, fun r hr => ?_⟩
    have hr' : r ∈ k :: k2 :: t := by
      unfold sortAR at hr
      exact (List.mergeSort_perm _ _).mem_iff.1 hr
    exact hcore r hr'

theorem analyze_all (B : Finset ℕ) : ∀ t : RT,
    AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, n.bag ∩ B = S ∧ n.bag ∈ t.bags) (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    have hcore : ∀ r ∈ ((ks.map (fun k => (k, analyze B k))).filter
        (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)))).map Prod.snd,
        AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, n.bag ∩ B = S ∧ n.bag ∈ (RT.node X ks).bags) r := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      refine AR.All.mono ?_ _ (ih k hk)
      intro S c ⟨hne, hn⟩
      refine ⟨hne, fun n hn' => ⟨(hn n hn').1, ?_⟩⟩
      exact (RT.bags_node X ks).2 (Or.inr ⟨k, hk, (hn n hn').2⟩)
    apply mkNode_all _ _ _ _ _ hcore
    · refine ⟨by simp, fun n hn => ?_⟩
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨rfl, (RT.bags_node X ks).2 (Or.inl rfl)⟩
    · intro k hk hkS ⟨hne, hn⟩
      refine ⟨by simp, fun n hn' => ?_⟩
      rcases List.mem_cons.1 hn' with rfl | hn'
      · exact ⟨rfl, (RT.bags_node X ks).2 (Or.inl rfl)⟩
      · obtain ⟨h1, h2⟩ := (hcore k hk).here
        obtain ⟨h1', h2'⟩ := h2 n hn'
        exact ⟨by rw [h1', hkS], h2'⟩

/-! ## the join of one analysis -/

theorem zadd_map {α : Type} (l : List α) (g1 g2 : α → ℕ) :
    zadd (l.map g1) (l.map g2) = l.map (fun x => g1 x + g2 x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [zadd] at ih ⊢

theorem joinKids_charF (kmax : ℕ) (f1 f2 f3 : Finset ℕ → ℕ) : ∀ ks : List AR,
    (∀ k ∈ ks, ∃ c ∈ joinC kmax (AR.charF f1 k) (AR.charF f2 k), DomC c (AR.charF f3 k)) →
    ∃ kk ∈ joinKids kmax (ks.map (AR.charF f1)) (ks.map (AR.charF f2)), DomCL kk (ks.map (AR.charF f3)) := by
  intro ks
  induction ks with
  | nil => intro _; exact ⟨[], by simp [joinKids], trivial⟩
  | cons k ks ih =>
    intro h
    obtain ⟨c, hc, hdc⟩ := h k (by simp)
    obtain ⟨kk, hkk, hdk⟩ := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    refine ⟨c :: kk, ?_, hdc, hdk⟩
    simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, kk, hkk, rfl⟩

theorem joinC_charF (kmax : ℕ) (f1 f2 f3 : Finset ℕ → ℕ) : ∀ r : AR,
    AR.All (fun S c => c ≠ [] ∧ ∀ n ∈ c, f3 n.bag + S.card = f1 n.bag + f2 n.bag ∧ S.card ≤ f1 n.bag ∧
      f3 n.bag ≤ kmax) r →
    ∃ c ∈ joinC kmax (AR.charF f1 r) (AR.charF f2 r), DomC c (AR.charF f3 r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    intro h
    obtain ⟨⟨hne, hn⟩, hks⟩ := (AR.all_run _ S c ks).1 h
    obtain ⟨kk, hkk, hdk⟩ := joinKids_charF kmax f1 f2 f3 ks (fun k hk => ih k hk (hks k hk))
    have hzip : zadd (c.map (fun n => f1 n.bag)) (c.map (fun n => f2 n.bag)) =
        c.map (fun n => f1 n.bag + f2 n.bag) := zadd_map c _ _
    have he3 : (zadd (c.map (fun n => f1 n.bag)) (c.map (fun n => f2 n.bag))).map (· - S.card) =
        c.map (fun n => f3 n.bag) := by
      rw [hzip, List.map_map]
      apply List.map_congr_left
      intro n hn'
      have := (hn n hn').1
      simp only [Function.comp]
      omega
    obtain ⟨d, hd, hdom⟩ := join_seq (s := S.card) (kmax := kmax) (e1 := c.map (fun n => f1 n.bag))
      (e2 := c.map (fun n => f2 n.bag)) (by simp) (by simpa using hne)
      (by intro x hx; obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hx; exact (hn n hn').2.1)
      (by
        rw [he3]
        intro x hx
        obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hx
        exact (hn n hn').2.2)
    rw [he3] at hdom
    refine ⟨node S d kk, ?_, ?_⟩
    · rw [AR.charF_run, AR.charF_run]
      unfold joinC
      rw [if_pos ⟨rfl, by simp⟩]
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨kk, hkk, d, hd, rfl⟩
    · rw [AR.charF_run]
      exact ⟨rfl, hdom, hdk⟩

/-! ## `char_join_dom` -/

theorem NT.bag_subset_under : ∀ t : NT, t.bag ⊆ t.under := by
  intro t
  induction t with
  | leaf => simp [NT.bag, NT.under]
  | intro v c ih =>
    intro x hx
    simp only [NT.bag, Finset.mem_insert] at hx
    simp only [NT.under, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ih hx)
  | forget v c ih =>
    intro x hx
    exact ih (Finset.mem_of_mem_erase hx)
  | join a b iha ihb =>
    intro x hx
    simp only [NT.bag] at hx
    simp only [NT.under, Finset.mem_union]
    exact Or.inl (iha hx)

/-! ## `joinC_mono` -/

end Lax689794Proofs.Chars

end SourceModule21

-- Lax689794Proofs.Chars.AnalyzeRT
section SourceModule22

/-!
# The analysis and its inverse (C3 infrastructure for `mergeReal_spec`)

* `Jk B S J` — `J` is *junk* below a node of label `S`: its analysis is a leaf run with label `⊆ S`;
* `Canon B M` — the invariants of an analysis `analyze B t` (non-empty chains, labels, junk, unpruned kids, sorted
  kids, a leaf run has a one-node chain);
* `analyze_canon : Canon B (analyze B t)` and `analyze_toRT : Canon B M → analyze B (M.toRT) = M`: reassembling a
  canonical analysis and analysing again gives it back.  Consequently `(analyze B t).toRT.char B = t.char B`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## `toRT` basics -/

theorem AR.toRTL_eq (ks : List AR) : AR.toRTL ks = ks.map AR.toRT := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [AR.toRTL, ih]

theorem AR.toRT_run (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    AR.toRT (.run S c ks) = AR.chainToRT c (ks.map AR.toRT) := by
  simp [AR.toRT, AR.toRTL_eq]

/-! ## sorting -/

theorem sortAR_pairwise (S : Finset ℕ) (l : List AR) :
    (sortAR S l).Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) := by
  have := List.pairwise_mergeSort (le := fun a b : AR => decide (CT.key S a.char ≤ CT.key S b.char))
    (by intro a b c h1 h2; simp at *; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total _ _) l
  simpa [sortAR] using this

theorem sortAR_of_pairwise {S : Finset ℕ} {l : List AR}
    (h : l.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char)) : sortAR S l = l := by
  unfold sortAR
  exact List.mergeSort_of_pairwise (by simpa using h)

theorem mem_sortAR {S : Finset ℕ} {l : List AR} {r : AR} : r ∈ sortAR S l ↔ r ∈ l :=
  (List.mergeSort_perm _ _).mem_iff

/-! ## canonical analyses -/

/-- `J` is junk below a node with label `S`. -/
def Jk (B S : Finset ℕ) (J : RT) : Prop := (analyze B J).isLeaf = true ∧ (analyze B J).S ⊆ S

/-- A kid `k` of a run with label `S` is *pruned* (junk) iff this Boolean holds. -/
def prunedB (S : Finset ℕ) (k : AR) : Bool := k.isLeaf && decide (k.S ⊆ S)

mutual
/-- The invariants of an analysis. -/
def Canon (B : Finset ℕ) : AR → Prop
  | .run S c ks =>
    c ≠ [] ∧ (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) ∧
    (∀ k ∈ ks, prunedB S k = false) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
    ks.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) ∧ (ks = [] → c.length = 1) ∧ CanonL B ks
def CanonL (B : Finset ℕ) : List AR → Prop
  | [] => True
  | k :: ks => Canon B k ∧ CanonL B ks
end

theorem canonL_iff (B : Finset ℕ) : ∀ ks : List AR, CanonL B ks ↔ ∀ k ∈ ks, Canon B k
  | [] => by simp [CanonL]
  | k :: ks => by simp [CanonL, canonL_iff B ks]

theorem canon_run (B S : Finset ℕ) (c : List CNode) (ks : List AR) :
    Canon B (.run S c ks) ↔
      c ≠ [] ∧ (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) ∧
      (∀ k ∈ ks, prunedB S k = false) ∧ (∀ k, ks = [k] → k.S ≠ S) ∧
      ks.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char) ∧ (ks = [] → c.length = 1) ∧
      ∀ k ∈ ks, Canon B k := by
  simp only [Canon, canonL_iff]

theorem prunedB_false_of_not {S : Finset ℕ} {k : AR} (h : (!(k.isLeaf && decide (k.S ⊆ S))) = true) :
    prunedB S k = false := by
  unfold prunedB
  cases hb : (k.isLeaf && decide (k.S ⊆ S)) <;> simp_all

theorem not_of_prunedB_false {S : Finset ℕ} {k : AR} (h : prunedB S k = false) :
    (!(k.isLeaf && decide (k.S ⊆ S))) = true := by
  unfold prunedB at h; simp [h]

theorem mkNode_canon (B S X : Finset ℕ) (junk : List RT) (core : List AR) (hS : X ∩ B = S)
    (hjunk : ∀ J ∈ junk, Jk B S J) (hcore : ∀ r ∈ core, Canon B r) (hunp : ∀ r ∈ core, prunedB S r = false) :
    Canon B (mkNode S X junk core) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp only [mkNode, canon_run]
    refine ⟨by simp, ?_, by simp, by simp, by simp, by simp, by simp⟩
    intro n hn
    simp only [List.mem_singleton] at hn
    subst hn
    exact ⟨hS, hjunk⟩
  · simp only [mkNode]
    have hk := hcore k (by simp)
    have hu := hunp k (by simp)
    obtain ⟨S', c, ks⟩ := k
    rw [canon_run] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk
    by_cases h : S' = S
    · subst h
      simp only [AR.S, AR.chain, AR.kids, if_true, canon_run]
      refine ⟨by simp, ?_, h3, h4, h5, ?_, h7⟩
      · intro n hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact ⟨hS, hjunk⟩
        · exact h2 n hn
      · intro hks
        exfalso
        subst hks
        simp [prunedB, AR.isLeaf, AR.kids, AR.S] at hu
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, canon_run]
      refine ⟨by simp, ?_, ?_, ?_, by simp, by simp, ?_⟩
      · intro n hn
        simp only [List.mem_singleton] at hn
        subst hn
        exact ⟨hS, hjunk⟩
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        subst hk'; exact hu
      · intro k' hk'
        simp only [List.cons.injEq, and_true] at hk'
        subst hk'; exact h
      · intro k' hk'
        simp only [List.mem_singleton] at hk'
        subst hk'; rw [canon_run]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · simp only [mkNode, canon_run]
    have hmem : ∀ r, r ∈ sortAR S (k :: k2 :: t) ↔ r ∈ k :: k2 :: t := fun r => mem_sortAR
    refine ⟨by simp, ?_, ?_, ?_, sortAR_pairwise S _, by simp [sortAR, ← List.length_eq_zero_iff, List.length_mergeSort], ?_⟩
    · intro n hn
      simp only [List.mem_singleton] at hn
      subst hn
      exact ⟨hS, hjunk⟩
    · intro r hr; exact hunp r ((hmem r).1 hr)
    · intro k' hk'
      have hl := (List.mergeSort_perm (k :: k2 :: t)
        (fun a b => decide (CT.key S a.char ≤ CT.key S b.char))).length_eq
      have : (sortAR S (k :: k2 :: t)).length = 1 := by rw [hk']; rfl
      unfold sortAR at this
      simp at this hl
    · intro r hr; exact hcore r ((hmem r).1 hr)

theorem analyze_canon (B : Finset ℕ) : ∀ t : RT, Canon B (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [analyze_node, analyzeNode_eq]
    apply mkNode_canon _ _ _ _ _ rfl
    · intro J hJ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hJ
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      simpa [Jk, Bool.and_eq_true] using hp2
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp1
      exact ih k hk
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
      exact prunedB_false_of_not hp2

/-! ## the inverse -/

theorem analyze_chainToRT (B S : Finset ℕ) (kids : List AR)
    (hinv : ∀ k ∈ kids, analyze B (AR.toRT k) = k) (hunp : ∀ k ∈ kids, prunedB S k = false)
    (hsingle : ∀ k, kids = [k] → k.S ≠ S)
    (hsort : kids.Pairwise (fun a b => CT.key S a.char ≤ CT.key S b.char)) :
    ∀ c : List CNode, c ≠ [] → (∀ n ∈ c, n.bag ∩ B = S ∧ ∀ J ∈ n.junk, Jk B S J) →
      (2 ≤ c.length → kids ≠ []) →
      analyze B (AR.chainToRT c (kids.map AR.toRT)) = .run S c kids := by
  intro c
  induction c with
  | nil => intro h; exact absurd rfl h
  | cons n r ih =>
    intro _ hc hlen
    obtain ⟨hn1, hn2⟩ := hc n (by simp)
    -- the junk part of the kid list
    have hjunkP : ∀ p ∈ n.junk.map (fun J => (J, analyze B J)), prunedB S p.2 = true := by
      intro p hp
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hp
      obtain ⟨h1, h2⟩ := hn2 J hJ
      simp [prunedB, h1, h2]
    have hkidsP : ∀ p ∈ kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k))), prunedB S p.2 = false := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      simp only [hinv k hk]
      exact hunp k hk
    -- analysis of `node n.bag L` when `L` is `junk ++ tail`
    have key : ∀ tailT : List RT, ∀ tailP : List (RT × AR),
        tailP = tailT.map (fun t => (t, analyze B t)) →
        (∀ p ∈ tailP, prunedB S p.2 = false) →
        analyze B (RT.node n.bag (n.junk ++ tailT)) =
          mkNode S n.bag n.junk (tailP.map Prod.snd) := by
      intro tailT tailP hP hpr
      rw [analyze_node, analyzeNode_eq, List.map_append, ← hP, hn1]
      have e1 : ((n.junk.map (fun J => (J, analyze B J))) ++ tailP).filter
          (fun p => p.2.isLeaf && decide (p.2.S ⊆ S)) = n.junk.map (fun J => (J, analyze B J)) := by
        rw [List.filter_append]
        rw [List.filter_eq_self.2 (by intro p hp; simpa [prunedB] using hjunkP p hp)]
        rw [List.filter_eq_nil_iff.2 (by intro p hp; simpa [prunedB] using hpr p hp)]
        simp
      have e2 : ((n.junk.map (fun J => (J, analyze B J))) ++ tailP).filter
          (fun p => !(p.2.isLeaf && decide (p.2.S ⊆ S))) = tailP := by
        rw [List.filter_append]
        rw [List.filter_eq_nil_iff.2 (by intro p hp; simpa [prunedB] using hjunkP p hp)]
        rw [List.filter_eq_self.2 (by intro p hp; exact not_of_prunedB_false (hpr p hp))]
        simp
      rw [e1, e2]
      have e3 : List.map (Prod.fst ∘ fun J => (J, analyze B J)) n.junk = n.junk := by
        simp [Function.comp_def]
      rw [List.map_map, e3]
    cases r with
    | nil =>
      simp only [AR.chainToRT]
      rw [key (kids.map AR.toRT) (kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k))))
        (by rw [List.map_map]; rfl) hkidsP]
      have : (kids.map (fun k => (AR.toRT k, analyze B (AR.toRT k)))).map Prod.snd = kids := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id kids]
        exact List.map_congr_left (fun k hk => hinv k hk)
      rw [this]
      rcases kids with _ | ⟨k, _ | ⟨k2, t⟩⟩
      · simp [mkNode]
      · simp only [mkNode]
        have := hsingle k rfl
        simp only [this, if_false]
      · simp only [mkNode]
        rw [sortAR_of_pairwise hsort]
    | cons m r' =>
      simp only [AR.chainToRT]
      have hk : kids ≠ [] := hlen (by simp)
      have hsub := ih (by simp) (fun n' hn' => hc n' (List.mem_cons_of_mem _ hn'))
        (fun h => hk)
      have hne : ∀ p ∈ [(AR.chainToRT (m :: r') (kids.map AR.toRT),
          analyze B (AR.chainToRT (m :: r') (kids.map AR.toRT)))], prunedB S p.2 = false := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [hsub, prunedB, AR.isLeaf, AR.kids]
        cases kids with
        | nil => exact absurd rfl hk
        | cons k ks => simp
      have := key [AR.chainToRT (m :: r') (kids.map AR.toRT)]
        [(AR.chainToRT (m :: r') (kids.map AR.toRT), analyze B (AR.chainToRT (m :: r') (kids.map AR.toRT)))]
        rfl hne
      rw [this]
      simp only [List.map_cons, List.map_nil, hsub, mkNode, AR.S, AR.chain, AR.kids, if_true]

theorem analyze_toRT (B : Finset ℕ) : ∀ M : AR, Canon B M → analyze B (AR.toRT M) = M := by
  intro M
  induction M using AR.ind with
  | _ S c ks ih =>
    intro h
    rw [canon_run] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [AR.toRT_run]
    apply analyze_chainToRT B S ks (fun k hk => ih k hk (h7 k hk)) h3 h4 h5 c h1 h2
    intro hl hks
    have := h6 hks
    omega

/-! ## the reassembled analysis is the same tree up to the order of the kids -/

theorem analyze_node_shape (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) =
      mkNode (X ∩ B) X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k)))
        ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)) := by
  rw [analyze_node, analyzeNode_eq]
  congr 1
  · rw [List.filter_map, List.map_map]
    have : (fun p : RT × AR => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)) ∘ (fun k => (k, analyze B k)) =
        fun k => prunedB (X ∩ B) (analyze B k) := by funext k; rfl
    rw [this]
    conv_rhs => rw [← List.map_id (ks.filter _)]
    exact List.map_congr_left (fun _ _ => rfl)
  · rw [List.filter_map, List.map_map]
    have : (fun p : RT × AR => !(p.2.isLeaf && decide (p.2.S ⊆ X ∩ B))) ∘ (fun k => (k, analyze B k)) =
        fun k => !prunedB (X ∩ B) (analyze B k) := by funext k; rfl
    rw [this]
    exact List.map_congr_left (fun _ _ => rfl)

theorem toRT_mkNode (S X : Finset ℕ) (junk : List RT) (core : List AR) (hne : ∀ k ∈ core, k.chain ≠ []) :
    ∃ core' : List AR, core'.Perm core ∧ AR.toRT (mkNode S X junk core) = RT.node X (junk ++ core'.map AR.toRT) := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · exact ⟨[], List.Perm.refl _, by simp [mkNode, AR.toRT_run, AR.chainToRT]⟩
  · refine ⟨[k], List.Perm.refl _, ?_⟩
    have hk := hne k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      obtain ⟨c0, r, rfl⟩ := List.exists_cons_of_ne_nil hk
      simp [mkNode, AR.toRT_run, AR.chainToRT, AR.S, AR.chain, AR.kids]
    · have : (AR.run S' c ks).S ≠ S := h
      simp [mkNode, this, AR.toRT_run, AR.chainToRT]
  · refine ⟨sortAR S (k :: k2 :: t), (List.mergeSort_perm _ _), ?_⟩
    simp [mkNode, AR.toRT_run, AR.chainToRT]

theorem chain_ne_nil_analyze (B : Finset ℕ) (t : RT) : (analyze B t).chain ≠ [] := by
  have := (analyze_all B t).here
  exact this.1

theorem toRT_analyze_shape (B X : Finset ℕ) (ks : List RT) :
    ∃ core' : List AR, core'.Perm ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)) ∧
      AR.toRT (analyze B (.node X ks)) =
        RT.node X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) ++ core'.map AR.toRT) := by
  rw [analyze_node_shape]
  apply toRT_mkNode
  intro r hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
  exact chain_ne_nil_analyze B k

theorem rootBag_toRT_analyze (B : Finset ℕ) (t : RT) : (AR.toRT (analyze B t)).rootBag = t.rootBag := by
  cases t with
  | node X ks =>
    obtain ⟨core', _, e⟩ := toRT_analyze_shape B X ks
    rw [e]; rfl

/-- membership of a kid of the reassembled analysis -/
theorem mem_toRT_analyze_kids (B X : Finset ℕ) (ks : List RT) {core' : List AR}
    (hp : core'.Perm ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B))) {K : RT} :
    K ∈ ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) ++ core'.map AR.toRT ↔
      ∃ k ∈ ks, K = (if prunedB (X ∩ B) (analyze B k) = true then k else AR.toRT (analyze B k)) := by
  rw [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨hk, hp1⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨K, hk, by simp [hp1]⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hp.mem_iff).1 hr)
      obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
      refine ⟨k, hk1, ?_⟩
      have : prunedB (X ∩ B) (analyze B k) = false := prunedB_false_of_not hk2
      simp [this]
  · rintro ⟨k, hk, rfl⟩
    by_cases h : prunedB (X ∩ B) (analyze B k) = true
    · left; exact ⟨by simpa [h] using hk, by simp [h]⟩
    · right
      have h' : prunedB (X ∩ B) (analyze B k) = false := by simpa using h
      refine ⟨analyze B k, (hp.mem_iff).2 (List.mem_map.2 ⟨k, List.mem_filter.2 ⟨hk, by simp [h']⟩, rfl⟩), ?_⟩
      simp [h']

theorem verts_toRT_analyze (B : Finset ℕ) : ∀ t : RT, (AR.toRT (analyze B t)).verts = t.verts := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e]
    ext x
    rw [RT.verts_node, RT.verts_node]
    apply or_congr_right
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨k, hk, rfl⟩ := (mem_toRT_analyze_kids B X ks hp).1 hK
      refine ⟨k, hk, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨_, (mem_toRT_analyze_kids B X ks hp).2 ⟨k, hk, rfl⟩, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx

theorem mem_bags_toRT_analyze (B : Finset ℕ) : ∀ (t : RT) (Y : Finset ℕ),
    Y ∈ (AR.toRT (analyze B t)).bags ↔ Y ∈ t.bags := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro Y
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e, RT.bags_node, RT.bags_node]
    apply or_congr_right
    constructor
    · rintro ⟨K, hK, hx⟩
      obtain ⟨k, hk, rfl⟩ := (mem_toRT_analyze_kids B X ks hp).1 hK
      refine ⟨k, hk, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨_, (mem_toRT_analyze_kids B X ks hp).2 ⟨k, hk, rfl⟩, ?_⟩
      by_cases h : prunedB (X ∩ B) (analyze B k) = true
      · simpa [h] using hx
      · simpa [h, ih k hk] using hx

/-! ### `Conn` is invariant under this rearrangement -/

theorem conn_node_rearr {X : Finset ℕ} {ks L : List RT} (ψ : RT → RT)
    (hv : ∀ k ∈ ks, (ψ k).verts = k.verts) (hr : ∀ k ∈ ks, (ψ k).rootBag = k.rootBag)
    (hc : ∀ k ∈ ks, k.Conn → (ψ k).Conn) (hperm : L.Perm (ks.map ψ)) (h : (RT.node X ks).Conn) :
    (RT.node X L).Conn := by
  obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff X ks).1 h
  rw [RT.conn_node_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hperm.mem_iff).1 hK)
    exact hc k hk (h1 k hk)
  · intro K hK v hvX hvK
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((hperm.mem_iff).1 hK)
    rw [hv k hk] at hvK
    rw [hr k hk]
    exact h2 k hk v hvX hvK
  · have hsymm : ∀ {x y : RT}, (∀ v ∈ x.verts, v ∈ y.verts → v ∈ X) → (∀ v ∈ y.verts, v ∈ x.verts → v ∈ X) :=
      fun hxy v hy hx => hxy v hx hy
    rw [List.Perm.pairwise_iff hsymm hperm]
    rw [List.pairwise_map]
    refine (List.Pairwise.and_mem.1 h3).imp ?_
    rintro a b ⟨ha, hb, hab⟩ v hva hvb
    rw [hv a ha] at hva
    rw [hv b hb] at hvb
    exact hab v hva hvb

theorem conn_toRT_analyze (B : Finset ℕ) : ∀ t : RT, t.Conn → (AR.toRT (analyze B t)).Conn := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro h
    obtain ⟨core', hp, e⟩ := toRT_analyze_shape B X ks
    rw [e]
    let ψ : RT → RT := fun k => if prunedB (X ∩ B) (analyze B k) = true then k else AR.toRT (analyze B k)
    have hks := (RT.conn_node_iff X ks).1 h
    apply conn_node_rearr (ks := ks) ψ ?_ ?_ ?_ ?_ h
    · intro k hk
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh]
      · simp [ψ, hh, verts_toRT_analyze]
    · intro k hk
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh]
      · simp [ψ, hh, rootBag_toRT_analyze]
    · intro k hk hck
      by_cases hh : prunedB (X ∩ B) (analyze B k) = true
      · simp [ψ, hh, hck]
      · simp only [ψ, hh]
        exact ih k hk hck
    · -- L ~ ks.map ψ
      have h1 : (ks.map ψ).Perm ((ks.filter (fun k => prunedB (X ∩ B) (analyze B k))).map ψ ++
          (ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map ψ) :=
        (((List.filter_append_perm (fun k => prunedB (X ∩ B) (analyze B k)) ks).map ψ).symm).trans
          (by rw [List.map_append])
      refine List.Perm.trans ?_ h1.symm
      have e1 : (ks.filter (fun k => prunedB (X ∩ B) (analyze B k))).map ψ =
          ks.filter (fun k => prunedB (X ∩ B) (analyze B k)) := by
        conv_rhs => rw [← List.map_id (ks.filter _)]
        apply List.map_congr_left
        intro k hk
        simp [ψ, (List.mem_filter.1 hk).2]
      have e2 : (ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map ψ =
          ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)).map AR.toRT := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k hk
        have : prunedB (X ∩ B) (analyze B k) = false := prunedB_false_of_not (List.mem_filter.1 hk).2
        simp [ψ, this]
      rw [e1, e2]
      exact List.Perm.append_left _ (hp.map AR.toRT)

theorem width_toRT_analyze {t : RT} {w : ℕ} (B : Finset ℕ) (h : t.Width w) : (AR.toRT (analyze B t)).Width w :=
  fun X hX => h X ((mem_bags_toRT_analyze B t X).1 hX)

end Lax689794Proofs.Chars

end SourceModule22

-- Lax689794Proofs.Chars.MergeIface
section SourceModule34

/-! ### `Lax689794Proofs.Seq.RingRealise` -/

section

/-!
# Realising a typical ring sum on exact sequences (S1)

`ringTyp (τ a) (τ b)` is computed from the *typical* forms; every element `d` of it is realised, up to
`≺`, by a genuine element `c ∈ a ⊕ b` of the exact sequences: `τ c ≺ d`.  This is
Lemma 3.13 applied to `a ≡ τ a`, `b ≡ τ b` (compare `ringTyp_cover_right`).
-/

namespace Lax689794Proofs.Seq

/-- **Ring-sum realisation.**  If `d ∈ ringTyp (τ a) (τ b)` then some `c ∈ a ⊕ b` has `τ c ≺ d`.
(For `a = []` the hypothesis is void, since `ringTyp [] _ = ∅`.) -/
theorem ringSum_realise {a b d : List ℕ} (h : d ∈ ringTyp (typical a) (typical b)) :
    ∃ c, RingSum a b c ∧ Dom (typical c) d := by
  by_cases ha : a = []
  · subst ha
    simp [ringTyp, typical] at h
  · obtain ⟨c, hc, hd⟩ := ringTyp_cover_right ha h
    obtain ⟨c₀, hc₀, rfl⟩ := (mem_ringTyp ha).mp hc
    exact ⟨c₀, hc₀, hd⟩

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Chars.MergeAR` -/

section

/-!
# `mergeAR`: existence and unfolding (C3, realisation of the join)

* `F3`, `F4` — aligned lists;
* `joinC_inv`, `joinKids_F3` — inversion of `joinC`;
* `mergeKids_F4`, `mergeAR_inv` — unfolding of `mergeAR = some`;
* `mergeAR_exists` — the merge succeeds for every option `c ∈ joinC …` of two analyses with non-empty chains.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## aligned lists -/

/-- `P` holds of aligned triples. -/
def F3 {α β γ : Type} (P : α → β → γ → Prop) : List α → List β → List γ → Prop
  | [], [], [] => True
  | a :: as, b :: bs, c :: cs => P a b c ∧ F3 P as bs cs
  | _, _, _ => False

/-- `P` holds of aligned quadruples. -/
def F4 {α β γ δ : Type} (P : α → β → γ → δ → Prop) : List α → List β → List γ → List δ → Prop
  | [], [], [], [] => True
  | a :: as, b :: bs, c :: cs, d :: ds => P a b c d ∧ F4 P as bs cs ds
  | _, _, _, _ => False

theorem F4.length_eq {α β γ δ : Type} {P : α → β → γ → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      as.length = bs.length ∧ as.length = cs.length ∧ as.length = ds.length
  | [], [], [], [], _ => ⟨rfl, rfl, rfl⟩
  | a :: as, b :: bs, c :: cs, d :: ds, h => by
    have := F4.length_eq h.2
    simp only [List.length_cons]
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## inversion of `joinC` -/

theorem joinC_inv {kmax : ℕ} {S S' : Finset ℕ} {y y' : List ℕ} {ks ks' : List CT} {c : CT}
    (h : c ∈ joinC kmax (node S y ks) (node S' y' ks')) :
    S = S' ∧ ks.length = ks'.length ∧ ∃ d kk, c = node S d kk ∧ kk ∈ joinKids kmax ks ks' ∧
      d ∈ (((ringTypList y y').map (fun d => d.map (· - S.card))).dedup.filter (fun d => d.all (· ≤ kmax))) := by
  unfold joinC at h
  by_cases hc : S = S' ∧ ks.length = ks'.length
  · rw [if_pos hc] at h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨kk, hkk, d, hd, rfl⟩ := h
    exact ⟨hc.1, hc.2, d, kk, rfl, hkk, hd⟩
  · rw [if_neg hc] at h
    simp at h

theorem joinKids_F3 (kmax : ℕ) {f g : AR → CT} : ∀ (ka kb : List AR) (kk : List CT),
    kk ∈ joinKids kmax (ka.map f) (kb.map g) → F3 (fun a b c => c ∈ joinC kmax (f a) (g b)) ka kb kk := by
  intro ka
  induction ka with
  | nil =>
    intro kb kk h
    cases kb with
    | nil => simp only [List.map_nil, joinKids, List.mem_singleton] at h; subst h; trivial
    | cons b kb => simp [joinKids] at h
  | cons a ka ih =>
    intro kb kk h
    cases kb with
    | nil => simp [joinKids] at h
    | cons b kb =>
      simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map] at h
      obtain ⟨c, hc, kk', hkk', rfl⟩ := h
      exact ⟨hc, ih kb kk' hkk'⟩

/-! ## unfolding `mergeAR` -/

theorem mergeKids_F4 : ∀ (ka kb : List AR) (tk : List CT) (ks : List AR), mergeKids ka kb tk = some ks →
    F4 (fun a b t m => mergeAR a b t = some m) ka kb tk ks := by
  intro ka
  induction ka with
  | nil =>
    intro kb tk ks h
    cases kb <;> cases tk <;> simp [mergeKids] at h
    subst h; trivial
  | cons a ka ih =>
    intro kb tk ks h
    cases kb with
    | nil => cases tk <;> simp [mergeKids] at h
    | cons b kb =>
      cases tk with
      | nil => simp [mergeKids] at h
      | cons t tk =>
        simp only [mergeKids] at h
        obtain ⟨r, hr, h2⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h2
        exact ⟨hr, ih kb tk rest hrest⟩

theorem mergeAR_inv {S S' : Finset ℕ} {na nb : List CNode} {ka kb : List AR} {T : Finset ℕ} {ty : List ℕ}
    {tk : List CT} {M : AR}
    (h : mergeAR (.run S na ka) (.run S' nb kb) (.node T ty tk) = some M) :
    ∃ Q kM, findPath (na.map (fun n => n.bag.card)) (nb.map (fun n => n.bag.card)) S.card ty = some Q ∧
      mergeKids ka kb tk = some kM ∧ M = .run S (mergeChain na nb none Q) kM := by
  unfold mergeAR at h
  split at h
  · simp at h
  · rename_i Q hQ
    obtain ⟨kM, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨Q, kM, hQ, hk, rfl⟩

/-! ## existence of the merge -/

/-- The path on the exact sequences behind a join option. -/
theorem exists_findPath {sa sb : List ℕ} {s kmax : ℕ} {d : List ℕ} (ha : sa ≠ []) (hb : sb ≠ [])
    (hd : d ∈ (((ringTypList (typical sa) (typical sb)).map (fun d => d.map (· - s))).dedup.filter
      (fun d => d.all (· ≤ kmax)))) : ∃ Q, findPath sa sb s d = some Q := by
  rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd
  obtain ⟨⟨e, he, rfl⟩, -⟩ := hd
  have he' := mem_ringTypList.1 he
  obtain ⟨c0, hc0, hdom⟩ := ringSum_realise he'
  obtain ⟨c', hc', -, hty, -⟩ := RingSum.short hc0 ha
  obtain ⟨Q, hQ, rfl⟩ := (mem_pathSums_iff ha hb).1 hc'
  have hdom' : Dom ((typical (pathSum sa sb Q)).map (· - s)) (e.map (· - s)) := by
    rw [hty]
    exact hdom.map_mono (fun x y h => Nat.sub_le_sub_right h s)
  exact findPath_complete hQ hdom' ha hb

theorem mergeKids_exists (kmax : ℕ) : ∀ (ka kb : List AR) (kk : List CT),
    (∀ k ∈ ka, ∀ (A' : AR) (c : CT), AR.All (fun _ c => c ≠ []) k → AR.All (fun _ c => c ≠ []) A' →
      c ∈ joinC kmax (AR.charF Finset.card k) (AR.charF Finset.card A') → ∃ M, mergeAR k A' c = some M) →
    (∀ k ∈ ka, AR.All (fun _ c => c ≠ []) k) → (∀ k ∈ kb, AR.All (fun _ c => c ≠ []) k) →
    kk ∈ joinKids kmax (ka.map (AR.charF Finset.card)) (kb.map (AR.charF Finset.card)) →
    ∃ ks, mergeKids ka kb kk = some ks := by
  intro ka
  induction ka with
  | nil =>
    intro kb kk _ _ _ h
    cases kb with
    | nil => simp only [List.map_nil, joinKids, List.mem_singleton] at h; subst h; exact ⟨[], rfl⟩
    | cons b kb => simp [joinKids] at h
  | cons a ka ih =>
    intro kb kk hex hna hnb h
    cases kb with
    | nil => simp [joinKids] at h
    | cons b kb =>
      simp only [List.map_cons, joinKids, List.mem_flatMap, List.mem_map] at h
      obtain ⟨c, hc, kk', hkk', rfl⟩ := h
      obtain ⟨M, hM⟩ := hex a (by simp) b c (hna a (by simp)) (hnb b (by simp)) hc
      obtain ⟨ks, hks⟩ := ih kb kk' (fun k hk => hex k (List.mem_cons_of_mem _ hk))
        (fun k hk => hna k (List.mem_cons_of_mem _ hk)) (fun k hk => hnb k (List.mem_cons_of_mem _ hk)) hkk'
      exact ⟨M :: ks, by simp only [mergeKids, hM, hks, Option.bind_some, Option.map_some]⟩

/-- Every option of the join of two analyses (with non-empty chains everywhere) is realised by `mergeAR`. -/
theorem mergeAR_exists (kmax : ℕ) : ∀ (A : AR) (A' : AR) (c : CT),
    AR.All (fun _ c => c ≠ []) A → AR.All (fun _ c => c ≠ []) A' →
    c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') → ∃ M, mergeAR A A' c = some M := by
  intro A
  induction A using AR.ind with
  | _ S na ka ih =>
    intro A' c hA hA' hc
    obtain ⟨S', nb, kb⟩ := A'
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, rfl, hkk, hd⟩ := joinC_inv hc
    have hna : na ≠ [] := hA.here
    have hnb : nb ≠ [] := hA'.here
    obtain ⟨Q, hQ⟩ := exists_findPath (s := S.card) (kmax := kmax) (sa := na.map (fun n => n.bag.card))
      (sb := nb.map (fun n => n.bag.card)) (by simpa using hna) (by simpa using hnb) (by
        simpa [List.map_map, Function.comp_def] using hd)
    obtain ⟨ks, hks⟩ := mergeKids_exists kmax ka kb kk
      (fun k hk A'' c' hk' hA'' hc' => ih k hk A'' c' hk' hA'' hc')
      (fun k hk => hA.kid hk) (fun k hk => hA'.kid hk) (by simpa [AR.charFL_eq] using hkk)
    refine ⟨.run S (mergeChain na nb none Q) ks, ?_⟩
    unfold mergeAR
    rw [hQ]
    simp only [hks, Option.map_some]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeBasic` -/

section

/-!
# Chains of an analysis as trees: indexing, local `Conn` facts, and the generic step for a merged node (C3)

* `cbag`, `cjunk`, `succL` — the `i`-th node of a chain `n` with tail `K`: its bag, its junk, and what hangs below it;
* `chainToRT_drop` — `chainToRT (n.drop i) K = node (cbag n i) (cjunk n i ++ succL n K i)`;
* `local_facts` — the local `Conn` conditions at the `i`-th node;
* `conn_merged_node` — the *generic step*: the `Conn` condition of a node whose bag is the union of an `A`-bag and a
  `B`-bag, given the local facts of both sides and of the successors.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## indexing a chain -/

def cbag (n : List CNode) (i : ℕ) : Finset ℕ := (n.getD i ⟨∅, []⟩).bag

def cjunk (n : List CNode) (i : ℕ) : List RT := (n.getD i ⟨∅, []⟩).junk

/-- What hangs below the `i`-th node: the rest of the chain, or the tail of the chain. -/
def succL (n : List CNode) (K : List RT) (i : ℕ) : List RT :=
  if i + 1 < n.length then [AR.chainToRT (n.drop (i + 1)) K] else K

theorem getD_chain {n : List CNode} {i : ℕ} (hi : i < n.length) : n.getD i ⟨∅, []⟩ = n[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem chainToRT_drop (n : List CNode) (K : List RT) {i : ℕ} (hi : i < n.length) :
    AR.chainToRT (n.drop i) K = .node (cbag n i) (cjunk n i ++ succL n K i) := by
  have hd : n.drop i = n[i] :: n.drop (i + 1) := List.drop_eq_getElem_cons hi
  unfold cbag cjunk succL
  rw [getD_chain hi, hd]
  by_cases h : i + 1 < n.length
  · rw [if_pos h]
    cases hdr : n.drop (i + 1) with
    | nil =>
      have : (n.drop (i + 1)).length = n.length - (i + 1) := List.length_drop
      rw [hdr] at this
      simp at this; omega
    | cons m r => simp [AR.chainToRT]
  · rw [if_neg h]
    have : n.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [this]
    simp [AR.chainToRT]

theorem succL_of_last {n : List CNode} {K : List RT} {i : ℕ} (h : ¬ (i + 1 < n.length)) : succL n K i = K := by
  simp [succL, h]

theorem succL_of_lt {n : List CNode} {K : List RT} {i : ℕ} (h : i + 1 < n.length) :
    succL n K i = [AR.chainToRT (n.drop (i + 1)) K] := by
  simp [succL, h]

theorem rootBag_chainToRT_drop (n : List CNode) (K : List RT) {i : ℕ} (hi : i < n.length) :
    (AR.chainToRT (n.drop i) K).rootBag = cbag n i := by
  rw [chainToRT_drop n K hi]; rfl

/-! ## local `Conn` facts -/

theorem conn_drop_succ {n : List CNode} {K : List RT} {i : ℕ} (hi : i + 1 < n.length)
    (h : (AR.chainToRT (n.drop i) K).Conn) : (AR.chainToRT (n.drop (i + 1)) K).Conn := by
  rw [chainToRT_drop n K (by omega)] at h
  obtain ⟨h1, -, -⟩ := (RT.conn_node_iff _ _).1 h
  apply h1
  rw [succL_of_lt hi]
  simp

theorem conn_drop {n : List CNode} {K : List RT} (h : (AR.chainToRT n K).Conn) :
    ∀ i, i < n.length → (AR.chainToRT (n.drop i) K).Conn := by
  intro i
  induction i with
  | zero => intro _; simpa using h
  | succ i ih => intro hi; exact conn_drop_succ hi (ih (by omega))

theorem local_facts {n : List CNode} {K : List RT} {i : ℕ} (hi : i < n.length)
    (h : (AR.chainToRT (n.drop i) K).Conn) :
    (∀ J ∈ cjunk n i, J.Conn) ∧ (∀ K' ∈ succL n K i, K'.Conn) ∧
    (∀ K' ∈ cjunk n i ++ succL n K i, ∀ v ∈ cbag n i, v ∈ K'.verts → v ∈ K'.rootBag) ∧
    (cjunk n i ++ succL n K i).Pairwise
      (fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag n i) := by
  rw [chainToRT_drop n K hi] at h
  obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff _ _).1 h
  refine ⟨fun J hJ => h1 J (List.mem_append_left _ hJ), fun K' hK' => h1 K' (List.mem_append_right _ hK'),
    h2, h3⟩

/-! ## vertices along a chain -/

theorem verts_drop (n : List CNode) (K : List RT) {i : ℕ} (hi : i < n.length) (x : ℕ) :
    x ∈ (AR.chainToRT (n.drop i) K).verts ↔
      x ∈ cbag n i ∨ (∃ J ∈ cjunk n i, x ∈ J.verts) ∨ ∃ K' ∈ succL n K i, x ∈ K'.verts := by
  rw [chainToRT_drop n K hi, RT.verts_node]
  simp only [List.mem_append]
  constructor
  · rintro (h | ⟨k, hk | hk, hx⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
    · exact Or.inr (Or.inr ⟨k, hk, hx⟩)
  · rintro (h | ⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, Or.inl hk, hx⟩
    · exact Or.inr ⟨k, Or.inr hk, hx⟩

theorem mem_vertsL {l : List RT} {x : ℕ} : x ∈ RT.vertsL l ↔ ∃ k ∈ l, x ∈ k.verts := RT.mem_vertsL_iff l x

theorem vertsL_succL_lt {n : List CNode} {K : List RT} {i : ℕ} (hi : i + 1 < n.length) (x : ℕ) :
    x ∈ RT.vertsL (succL n K i) ↔
      x ∈ cbag n (i + 1) ∨ x ∈ RT.vertsL (cjunk n (i + 1)) ∨ x ∈ RT.vertsL (succL n K (i + 1)) := by
  rw [succL_of_lt hi, mem_vertsL]
  simp only [List.mem_singleton, exists_eq_left]
  rw [verts_drop n K hi, mem_vertsL, mem_vertsL]

theorem vertsL_sub_verts_chainToRT (r : List CNode) (K : List RT) :
    ∀ x ∈ RT.vertsL K, x ∈ (AR.chainToRT r K).verts := by
  intro x hx
  rw [mem_vertsL] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  cases r with
  | nil =>
    rw [AR.chainToRT, RT.verts_node]
    exact Or.inr ⟨k, hk, hxk⟩
  | cons a r =>
    cases r with
    | nil =>
      rw [AR.chainToRT, RT.verts_node]
      exact Or.inr ⟨k, List.mem_append_right _ hk, hxk⟩
    | cons b r =>
      rw [AR.chainToRT, RT.verts_node]
      exact Or.inr ⟨AR.chainToRT (b :: r) K, List.mem_append_right _ (List.mem_singleton_self _),
        vertsL_sub_verts_chainToRT (b :: r) K x (mem_vertsL.2 ⟨k, hk, hxk⟩)⟩

theorem vertsL_sub_succL {n : List CNode} {K : List RT} {i : ℕ} (hi : i < n.length) :
    ∀ x ∈ RT.vertsL K, x ∈ RT.vertsL (succL n K i) := by
  intro x hx
  by_cases h : i + 1 < n.length
  · rw [succL_of_lt h, mem_vertsL]
    exact ⟨_, List.mem_singleton_self _, vertsL_sub_verts_chainToRT _ _ x hx⟩
  · rw [succL_of_last h]; exact hx

/-- The `B`-vertices below the `i`-th node are those of the label and of the tail. -/
theorem reg_succ {n : List CNode} {K : List RT} {B S : Finset ℕ}
    (hbag : ∀ x ∈ n, x.bag ∩ B = S) (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ∩ B ⊆ S) :
    ∀ d i, n.length = i + 1 + d → ∀ x ∈ RT.vertsL (succL n K i), x ∈ B → x ∈ S ∨ (x ∈ RT.vertsL K) := by
  intro d
  induction d with
  | zero =>
    intro i hi x hx hxB
    rw [succL_of_last (by omega)] at hx
    exact Or.inr hx
  | succ d ih =>
    intro i hi x hx hxB
    have hlt : i + 1 < n.length := by omega
    rw [vertsL_succL_lt hlt] at hx
    rcases hx with hx | hx | hx
    · left
      have hmem : n[i + 1] ∈ n := List.getElem_mem hlt
      have := hbag _ hmem
      have hb : cbag n (i + 1) = n[i + 1].bag := by unfold cbag; rw [getD_chain hlt]
      rw [hb] at hx
      rw [← this]; exact Finset.mem_inter.2 ⟨hx, hxB⟩
    · left
      have hmem : n[i + 1] ∈ n := List.getElem_mem hlt
      have hj' : cjunk n (i + 1) = n[i + 1].junk := by unfold cjunk; rw [getD_chain hlt]
      rw [hj', mem_vertsL] at hx
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact hjunk _ hmem J hJ (Finset.mem_inter.2 ⟨hxJ, hxB⟩)
    · exact ih (i + 1) (by omega) x hx hxB

theorem reg_verts {n : List CNode} {K : List RT} {B S : Finset ℕ}
    (hbag : ∀ x ∈ n, x.bag ∩ B = S) (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ∩ B ⊆ S)
    {i : ℕ} (hi : i < n.length) : ∀ x ∈ RT.vertsL (succL n K i), x ∈ B → x ∈ S ∨ (x ∈ RT.vertsL K) :=
  reg_succ hbag hjunk (n.length - (i + 1)) i (by omega)

/-! ## the generic step for a merged node -/

theorem conn_merged_node {B Ua Ub S XA XB : Finset ℕ} {ci cj NM : List RT}
    (hU : Ua ∩ Ub = B) (hXA : XA ⊆ Ua) (hXB : XB ⊆ Ub) (hAB : XA ∩ B = S) (hBB : XB ∩ B = S)
    (hciC : ∀ J ∈ ci, J.Conn) (hciV : ∀ J ∈ ci, J.verts ⊆ Ua) (hciB : ∀ J ∈ ci, J.verts ∩ B ⊆ S)
    (hciR : ∀ J ∈ ci, ∀ v ∈ XA, v ∈ J.verts → v ∈ J.rootBag)
    (hciP : ci.Pairwise (fun J1 J2 => ∀ v, v ∈ J1.verts → v ∈ J2.verts → v ∈ XA))
    (hcjC : ∀ J ∈ cj, J.Conn) (hcjV : ∀ J ∈ cj, J.verts ⊆ Ub) (hcjB : ∀ J ∈ cj, J.verts ∩ B ⊆ S)
    (hcjR : ∀ J ∈ cj, ∀ v ∈ XB, v ∈ J.verts → v ∈ J.rootBag)
    (hcjP : cj.Pairwise (fun J1 J2 => ∀ v, v ∈ J1.verts → v ∈ J2.verts → v ∈ XB))
    (hNC : ∀ K ∈ NM, K.Conn)
    (hNA1 : ∀ K ∈ NM, ∀ v ∈ XA, v ∈ K.verts → v ∈ K.rootBag)
    (hNB1 : ∀ K ∈ NM, ∀ v ∈ XB, v ∈ K.verts → v ∈ K.rootBag)
    (hNA2 : ∀ J ∈ ci, ∀ K ∈ NM, ∀ v, v ∈ J.verts → v ∈ K.verts → v ∈ XA)
    (hNB2 : ∀ J ∈ cj, ∀ K ∈ NM, ∀ v, v ∈ J.verts → v ∈ K.verts → v ∈ XB)
    (hNP : NM.Pairwise (fun K1 K2 => ∀ v, v ∈ K1.verts → v ∈ K2.verts → v ∈ XA ∪ XB)) :
    (RT.node (XA ∪ XB) (ci ++ cj ++ NM)).Conn := by
  have hSA : S ⊆ XA := by rw [← hAB]; exact Finset.inter_subset_left
  have hSB : S ⊆ XB := by rw [← hBB]; exact Finset.inter_subset_left
  rw [RT.conn_node_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases List.mem_append.1 hK with hK | hK
    · rcases List.mem_append.1 hK with hK | hK
      · exact hciC K hK
      · exact hcjC K hK
    · exact hNC K hK
  · intro K hK v hv hvK
    rcases List.mem_append.1 hK with hK | hK
    · rcases List.mem_append.1 hK with hK | hK
      · -- junk of the A side
        rcases Finset.mem_union.1 hv with hv | hv
        · exact hciR K hK v hv hvK
        · have hvB : v ∈ B := by
            rw [← hU]; exact Finset.mem_inter.2 ⟨hciV K hK hvK, hXB hv⟩
          have : v ∈ S := by rw [← hBB]; exact Finset.mem_inter.2 ⟨hv, hvB⟩
          exact hciR K hK v (hSA this) hvK
      · rcases Finset.mem_union.1 hv with hv | hv
        · have hvB : v ∈ B := by
            rw [← hU]; exact Finset.mem_inter.2 ⟨hXA hv, hcjV K hK hvK⟩
          have : v ∈ S := by rw [← hAB]; exact Finset.mem_inter.2 ⟨hv, hvB⟩
          exact hcjR K hK v (hSB this) hvK
        · exact hcjR K hK v hv hvK
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact hNA1 K hK v hv hvK
      · exact hNB1 K hK v hv hvK
  · rw [List.pairwise_append]
    refine ⟨?_, hNP, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hciP.imp (fun {a b} h v h1 h2 => Finset.mem_union_left _ (h v h1 h2)),
        hcjP.imp (fun {a b} h v h1 h2 => Finset.mem_union_right _ (h v h1 h2)), ?_⟩
      intro J1 hJ1 J2 hJ2 v hv1 hv2
      have hvB : v ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨hciV J1 hJ1 hv1, hcjV J2 hJ2 hv2⟩
      exact Finset.mem_union_left _ (hSA (hciB J1 hJ1 (Finset.mem_inter.2 ⟨hv1, hvB⟩)))
    · intro J hJ K hK v hvJ hvK
      rcases List.mem_append.1 hJ with hJ | hJ
      · exact Finset.mem_union_left _ (hNA2 J hJ K hK v hvJ hvK)
      · exact Finset.mem_union_right _ (hNB2 J hJ K hK v hvJ hvK)

/-! ## aligned lists -/

theorem F3.mem_mid {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs → ∀ m ∈ ms, ∃ a ∈ as, ∃ b ∈ bs, P m a b
  | [], [], [], _, m, hm => by simp at hm
  | m0 :: ms, a0 :: as, b0 :: bs, h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨a0, by simp, b0, by simp, h.1⟩
    · obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid h.2 m hm
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hP⟩
  | [], [], _ :: _, h, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F3])

theorem F3.mem_left {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs → ∀ a ∈ as, ∃ m ∈ ms, ∃ b ∈ bs, P m a b
  | [], [], [], _, a, ha => by simp at ha
  | m0 :: ms, a0 :: as, b0 :: bs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨m0, by simp, b0, by simp, h.1⟩
    · obtain ⟨m, hm, b, hb, hP⟩ := F3.mem_left h.2 a ha
      exact ⟨m, List.mem_cons_of_mem _ hm, b, List.mem_cons_of_mem _ hb, hP⟩
  | [], [], _ :: _, h, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F3])

theorem F3.mem_right {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs → ∀ b ∈ bs, ∃ m ∈ ms, ∃ a ∈ as, P m a b
  | [], [], [], _, b, hb => by simp at hb
  | m0 :: ms, a0 :: as, b0 :: bs, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨m0, by simp, a0, by simp, h.1⟩
    · obtain ⟨m, hm, a, ha, hP⟩ := F3.mem_right h.2 b hb
      exact ⟨m, List.mem_cons_of_mem _ hm, a, List.mem_cons_of_mem _ ha, hP⟩
  | [], [], _ :: _, h, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F3])

/-- Pairwise relations transfer along aligned lists. -/
theorem F3.pairwise {α β γ : Type} {P : α → β → γ → Prop} {RA : β → β → Prop} {RB : γ → γ → Prop}
    {R : α → α → Prop} :
    ∀ {ms : List α} {as : List β} {bs : List γ}, F3 P ms as bs →
      (∀ m1 ∈ ms, ∀ a1 ∈ as, ∀ b1 ∈ bs, ∀ m2 ∈ ms, ∀ a2 ∈ as, ∀ b2 ∈ bs,
        P m1 a1 b1 → P m2 a2 b2 → RA a1 a2 → RB b1 b2 → R m1 m2) →
      as.Pairwise RA → bs.Pairwise RB → ms.Pairwise R
  | [], [], [], _, _, _, _ => List.Pairwise.nil
  | m0 :: ms, a0 :: as, b0 :: bs, h, hstep, hA, hB => by
    rw [List.pairwise_cons] at hA hB ⊢
    refine ⟨fun m hm => ?_, F3.pairwise h.2 ?_ hA.2 hB.2⟩
    · obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid h.2 m hm
      exact hstep m0 (by simp) a0 (by simp) b0 (by simp) m (List.mem_cons_of_mem _ hm)
        a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h.1 hP (hA.1 a ha) (hB.1 b hb)
    · intro m1 hm1 a1 ha1 b1 hb1 m2 hm2 a2 ha2 b2 hb2
      exact hstep m1 (List.mem_cons_of_mem _ hm1) a1 (List.mem_cons_of_mem _ ha1) b1 (List.mem_cons_of_mem _ hb1)
        m2 (List.mem_cons_of_mem _ hm2) a2 (List.mem_cons_of_mem _ ha2) b2 (List.mem_cons_of_mem _ hb2)
  | [], [], _ :: _, h, _, _, _ => absurd h (by simp [F3])
  | [], _ :: _, _, h, _, _, _ => absurd h (by simp [F3])
  | _ :: _, [], _, h, _, _, _ => absurd h (by simp [F3])
  | _ :: _, _ :: _, [], h, _, _, _ => absurd h (by simp [F3])

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeSide` -/

section

/-!
# One side of a merged chain (C3)

`PA n K i b` is the set of vertices below and at the `i`-th node of the chain `n` with tail `K` (the junk of the
node itself only if `b`).  The *side lemmas* describe how it changes when the merged path moves from the `i`-th to
the `i'`-th node of this side (`i' = i` or `i' = i + 1`); they are used for both sides of the merge.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- The vertices at and below the `i`-th node (the junk of the node itself only if `b`). -/
def PA (n : List CNode) (K : List RT) (i : ℕ) (b : Bool) : Finset ℕ :=
  cbag n i ∪ (if b then RT.vertsL (cjunk n i) else ∅) ∪ RT.vertsL (succL n K i)

theorem mem_PA {n : List CNode} {K : List RT} {i : ℕ} {b : Bool} {x : ℕ} :
    x ∈ PA n K i b ↔ x ∈ cbag n i ∨ (b = true ∧ x ∈ RT.vertsL (cjunk n i)) ∨ x ∈ RT.vertsL (succL n K i) := by
  unfold PA
  cases b <;> simp [or_assoc]

/-- Moving to the same or the next node. -/
theorem PA_same {n : List CNode} {K : List RT} {i : ℕ} :
    PA n K i false = cbag n i ∪ RT.vertsL (succL n K i) := by
  unfold PA; simp

theorem PA_next {n : List CNode} {K : List RT} {i : ℕ} (hi : i + 1 < n.length) :
    PA n K (i + 1) true = RT.vertsL (succL n K i) := by
  ext x
  rw [mem_PA, vertsL_succL_lt hi]
  simp [or_assoc]

/-- The relation between the sets at `i` and at `i'` ∈ {i, i+1}. -/
theorem PA_step {n : List CNode} {K : List RT} {i i' : ℕ} (hi' : i' < n.length) (h : i' = i ∨ i' = i + 1) (b : Bool) :
    PA n K i b = cbag n i ∪ (if b then RT.vertsL (cjunk n i) else ∅) ∪ PA n K i' (decide (i ≠ i')) := by
  rcases h with rfl | rfl
  · simp only [ne_eq, not_true_eq_false, decide_false]
    rw [PA_same]
    unfold PA
    ext x; simp only [Finset.mem_union]; try tauto
  · have : decide (i ≠ i + 1) = true := by simp
    rw [this, PA_next hi']
    unfold PA
    ext x; simp only [Finset.mem_union]; try tauto

theorem PA_sub_step {n : List CNode} {K : List RT} {i i' : ℕ} (hi' : i' < n.length) (h : i' = i ∨ i' = i + 1) :
    ∀ x ∈ PA n K i' (decide (i ≠ i')), x ∈ cbag n i ∨ x ∈ RT.vertsL (succL n K i) := by
  intro x hx
  rcases h with rfl | rfl
  · simp only [ne_eq, not_true_eq_false, decide_false] at hx
    rw [PA_same] at hx
    exact Finset.mem_union.1 hx
  · have : decide (i ≠ i + 1) = true := by simp
    rw [this, PA_next hi'] at hx
    exact Or.inr hx

/-- Facts of one side used at a merged node. -/
theorem side_conn {n : List CNode} {K : List RT} {i i' : ℕ} (hi : i < n.length) (hi' : i' < n.length)
    (h : i' = i ∨ i' = i + 1)
    (hAr : ∀ K' ∈ cjunk n i ++ succL n K i, ∀ v ∈ cbag n i, v ∈ K'.verts → v ∈ K'.rootBag)
    (hAp : (cjunk n i ++ succL n K i).Pairwise
      (fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag n i)) :
    (∀ v ∈ cbag n i, v ∈ PA n K i' (decide (i ≠ i')) → v ∈ cbag n i') ∧
    (∀ J ∈ cjunk n i, ∀ v ∈ J.verts, v ∈ PA n K i' (decide (i ≠ i')) → v ∈ cbag n i) := by
  constructor
  · intro v hv hvP
    rcases h with rfl | rfl
    · exact hv
    · have : decide (i ≠ i + 1) = true := by simp
      rw [this, PA_next hi', mem_vertsL] at hvP
      obtain ⟨K', hK', hvK⟩ := hvP
      have := hAr K' (List.mem_append_right _ hK') v hv hvK
      rw [succL_of_lt hi', List.mem_singleton] at hK'
      subst hK'
      rw [rootBag_chainToRT_drop n K hi'] at this
      exact this
  · intro J hJ v hvJ hvP
    rcases PA_sub_step hi' h v hvP with h1 | h1
    · exact h1
    · rw [mem_vertsL] at h1
      obtain ⟨K', hK', hvK⟩ := h1
      rw [List.pairwise_append] at hAp
      exact hAp.2.2 J hJ K' hK' v hvJ hvK

/-- Coverage: what is below the `i`-th node is covered by what is at the `i'`-th. -/
theorem side_bags {n : List CNode} {K : List RT} {i i' : ℕ} (hi : i < n.length) (hi' : i' < n.length)
    (h : i' = i ∨ i' = i + 1) :
    ∀ K' ∈ succL n K i, ∀ X ∈ K'.bags,
      X = cbag n i' ∨ ((decide (i ≠ i') = true) ∧ ∃ J ∈ cjunk n i', X ∈ J.bags) ∨ ∃ K'' ∈ succL n K i', X ∈ K''.bags := by
  intro K' hK' X hX
  rcases h with rfl | rfl
  · right; right; exact ⟨K', hK', hX⟩
  · rw [succL_of_lt hi', List.mem_singleton] at hK'
    subst hK'
    rw [chainToRT_drop n K hi', RT.bags_node] at hX
    rcases hX with hX | ⟨J, hJ, hX⟩
    · left; exact hX
    · rcases List.mem_append.1 hJ with hJ | hJ
      · right; left; exact ⟨by simp, J, hJ, hX⟩
      · right; right; exact ⟨J, hJ, hX⟩

/-! ## the `B`-vertices of a side -/

theorem PA_inter_B {n : List CNode} {K : List RT} {B S : Finset ℕ}
    (hbag : ∀ x ∈ n, x.bag ∩ B = S) (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ∩ B ⊆ S)
    {i : ℕ} (hi : i < n.length) (b : Bool) :
    ∀ x ∈ PA n K i b, x ∈ B → x ∈ S ∨ x ∈ RT.vertsL K := by
  intro x hx hxB
  rw [mem_PA] at hx
  have hmem : n[i] ∈ n := List.getElem_mem hi
  rcases hx with hx | ⟨-, hx⟩ | hx
  · left
    have hb : cbag n i = n[i].bag := by unfold cbag; rw [getD_chain hi]
    rw [hb] at hx
    rw [← hbag _ hmem]; exact Finset.mem_inter.2 ⟨hx, hxB⟩
  · left
    have hj' : cjunk n i = n[i].junk := by unfold cjunk; rw [getD_chain hi]
    rw [hj', mem_vertsL] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    exact hjunk _ hmem J hJ (Finset.mem_inter.2 ⟨hxJ, hxB⟩)
  · exact reg_verts hbag hjunk hi x hx hxB

theorem S_sub_PA {n : List CNode} {K : List RT} {B S : Finset ℕ} (hbag : ∀ x ∈ n, x.bag ∩ B = S)
    {i : ℕ} (hi : i < n.length) (b : Bool) : S ⊆ PA n K i b := by
  intro x hx
  rw [mem_PA]
  left
  have hmem : n[i] ∈ n := List.getElem_mem hi
  have hb : cbag n i = n[i].bag := by unfold cbag; rw [getD_chain hi]
  rw [hb]
  have := hbag _ hmem
  rw [← this] at hx
  exact (Finset.mem_inter.1 hx).1

theorem vertsL_sub_PA {n : List CNode} {K : List RT} {i : ℕ} (hi : i < n.length) (b : Bool) :
    ∀ x ∈ RT.vertsL K, x ∈ PA n K i b := by
  intro x hx
  rw [mem_PA]
  exact Or.inr (Or.inr (vertsL_sub_succL hi x hx))

theorem succL_verts_sub {n : List CNode} {K : List RT} {U : Finset ℕ} (hbag : ∀ x ∈ n, x.bag ⊆ U)
    (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ⊆ U) (hK : ∀ K' ∈ K, K'.verts ⊆ U) :
    ∀ d i, n.length = i + 1 + d → ∀ x ∈ RT.vertsL (succL n K i), x ∈ U := by
  intro d
  induction d with
  | zero =>
    intro i hi x hx
    rw [succL_of_last (by omega), mem_vertsL] at hx
    obtain ⟨K', hK', hxK⟩ := hx
    exact hK K' hK' hxK
  | succ d ih =>
    intro i hi x hx
    have hlt : i + 1 < n.length := by omega
    rw [vertsL_succL_lt hlt] at hx
    have hmem : n[i + 1] ∈ n := List.getElem_mem hlt
    rcases hx with hx | hx | hx
    · have hb : cbag n (i + 1) = n[i + 1].bag := by unfold cbag; rw [getD_chain hlt]
      rw [hb] at hx
      exact hbag _ hmem hx
    · have hj' : cjunk n (i + 1) = n[i + 1].junk := by unfold cjunk; rw [getD_chain hlt]
      rw [hj', mem_vertsL] at hx
      obtain ⟨J, hJ, hxJ⟩ := hx
      exact hjunk _ hmem J hJ hxJ
    · exact ih (i + 1) (by omega) x hx

theorem PA_sub_U {n : List CNode} {K : List RT} {U : Finset ℕ} (hbag : ∀ x ∈ n, x.bag ⊆ U)
    (hjunk : ∀ x ∈ n, ∀ J ∈ x.junk, J.verts ⊆ U) (hK : ∀ K' ∈ K, K'.verts ⊆ U) {i : ℕ} (hi : i < n.length)
    (b : Bool) : PA n K i b ⊆ U := by
  intro x hx
  have hmem : n[i] ∈ n := List.getElem_mem hi
  rw [mem_PA] at hx
  rcases hx with hx | ⟨-, hx⟩ | hx
  · have hb : cbag n i = n[i].bag := by unfold cbag; rw [getD_chain hi]
    rw [hb] at hx; exact hbag _ hmem hx
  · have hj' : cjunk n i = n[i].junk := by unfold cjunk; rw [getD_chain hi]
    rw [hj', mem_vertsL] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    exact hjunk _ hmem J hJ hxJ
  · exact succL_verts_sub hbag hjunk hK (n.length - (i + 1)) i (by omega) x hx

theorem cbag_mem {n : List CNode} {i : ℕ} (hi : i < n.length) : cbag n i = n[i].bag := by
  unfold cbag; rw [getD_chain hi]

theorem cjunk_mem {n : List CNode} {i : ℕ} (hi : i < n.length) : cjunk n i = n[i].junk := by
  unfold cjunk; rw [getD_chain hi]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeConn` -/

section

/-!
# `Conn` of a merged chain (C3)

The interface `MergeI KM KA KB` says that the tree `KM` is a merge of `KA` and `KB`: it is connected, its vertices and
root bag are the unions, and every bag of `KA`, `KB` is contained in a bag of `KM`.  `MergeCtx` collects the
hypotheses on the two chains and the merged kid trees; `chain_claim` proves the interface for the merged chain by
induction along the lattice path.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

structure MergeI (KM KA KB : RT) : Prop where
  conn : KM.Conn
  verts : KM.verts = KA.verts ∪ KB.verts
  root : KM.rootBag = KA.rootBag ∪ KB.rootBag
  bagsA : ∀ X ∈ KA.bags, ∃ Y ∈ KM.bags, X ⊆ Y
  bagsB : ∀ X ∈ KB.bags, ∃ Y ∈ KM.bags, X ⊆ Y

structure MergeCtx (B Ua Ub S : Finset ℕ) (nA nB : List CNode) (kAT kBT kMT : List RT) : Prop where
  hU : Ua ∩ Ub = B
  Abag : ∀ x ∈ nA, x.bag ⊆ Ua ∧ x.bag ∩ B = S
  Bbag : ∀ x ∈ nB, x.bag ⊆ Ub ∧ x.bag ∩ B = S
  Ajunk : ∀ x ∈ nA, ∀ J ∈ x.junk, J.verts ⊆ Ua ∧ J.verts ∩ B ⊆ S
  Bjunk : ∀ x ∈ nB, ∀ J ∈ x.junk, J.verts ⊆ Ub ∧ J.verts ∩ B ⊆ S
  Akid : ∀ K ∈ kAT, K.verts ⊆ Ua
  Bkid : ∀ K ∈ kBT, K.verts ⊆ Ub
  Aconn : (AR.chainToRT nA kAT).Conn
  Bconn : (AR.chainToRT nB kBT).Conn
  kids : F3 (fun KM KA KB => MergeI KM KA KB ∧ KA.verts ∩ B = KB.verts ∩ B) kMT kAT kBT

/-! ## small helpers -/

theorem sub_ite {α : Type} (b : Bool) (l : List α) : (if b = true then l else []).Sublist l := by
  cases b <;> simp

theorem mem_vertsL_ite (b : Bool) (l : List RT) (x : ℕ) :
    x ∈ RT.vertsL (if b = true then l else []) ↔ b = true ∧ x ∈ RT.vertsL l := by
  cases b <;> simp [RT.mem_vertsL_iff]

theorem vertsL_kids {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) (x : ℕ) :
    x ∈ RT.vertsL kMT ↔ x ∈ RT.vertsL kAT ∨ x ∈ RT.vertsL kBT := by
  rw [mem_vertsL, mem_vertsL, mem_vertsL]
  constructor
  · rintro ⟨K, hK, hx⟩
    obtain ⟨a, ha, b, hb, hI, _⟩ := F3.mem_mid ctx.kids K hK
    rw [hI.verts] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl ⟨a, ha, hx⟩
    · exact Or.inr ⟨b, hb, hx⟩
  · rintro (⟨a, ha, hx⟩ | ⟨b, hb, hx⟩)
    · obtain ⟨m, hm, b, hb, hI, _⟩ := F3.mem_left ctx.kids a ha
      exact ⟨m, hm, by rw [hI.verts]; exact Finset.mem_union_left _ hx⟩
    · obtain ⟨m, hm, a, ha, hI, _⟩ := F3.mem_right ctx.kids b hb
      exact ⟨m, hm, by rw [hI.verts]; exact Finset.mem_union_right _ hx⟩

theorem kids_agree {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) (x : ℕ) (hx : x ∈ B) :
    x ∈ RT.vertsL kAT ↔ x ∈ RT.vertsL kBT := by
  rw [mem_vertsL, mem_vertsL]
  constructor
  · rintro ⟨a, ha, hxa⟩
    obtain ⟨m, hm, b, hb, hI, hag⟩ := F3.mem_left ctx.kids a ha
    have : x ∈ a.verts ∩ B := Finset.mem_inter.2 ⟨hxa, hx⟩
    rw [hag] at this
    exact ⟨b, hb, (Finset.mem_inter.1 this).1⟩
  · rintro ⟨b, hb, hxb⟩
    obtain ⟨m, hm, a, ha, hI, hag⟩ := F3.mem_right ctx.kids b hb
    have : x ∈ b.verts ∩ B := Finset.mem_inter.2 ⟨hxb, hx⟩
    rw [← hag] at this
    exact ⟨a, ha, (Finset.mem_inter.1 this).1⟩

/-- A `B`-vertex below a node on one side is below (the same-indexed node of) the other. -/
theorem PA_cross {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j : ℕ} (hi : i < nA.length) (hj : j < nB.length)
    (b1 b2 : Bool) : ∀ x ∈ B, x ∈ PA nB kBT j b2 → x ∈ PA nA kAT i b1 := by
  intro x hxB hx
  rcases PA_inter_B (fun x hx => (ctx.Bbag x hx).2) (fun x hx J hJ => (ctx.Bjunk x hx J hJ).2) hj b2 x hx hxB with h | h
  · exact S_sub_PA (fun x hx => (ctx.Abag x hx).2) hi b1 h
  · exact vertsL_sub_PA hi b1 x ((kids_agree ctx x hxB).2 h)

theorem PB_cross {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j : ℕ} (hi : i < nA.length) (hj : j < nB.length)
    (b1 b2 : Bool) : ∀ x ∈ B, x ∈ PA nA kAT i b1 → x ∈ PA nB kBT j b2 := by
  intro x hxB hx
  rcases PA_inter_B (fun x hx => (ctx.Abag x hx).2) (fun x hx J hJ => (ctx.Ajunk x hx J hJ).2) hi b1 x hx hxB with h | h
  · exact S_sub_PA (fun x hx => (ctx.Bbag x hx).2) hj b2 h
  · exact vertsL_sub_PA hj b2 x ((kids_agree ctx x hxB).1 h)

theorem mem_vertsL_append {l1 l2 : List RT} {x : ℕ} :
    x ∈ RT.vertsL (l1 ++ l2) ↔ x ∈ RT.vertsL l1 ∨ x ∈ RT.vertsL l2 := by
  rw [mem_vertsL, mem_vertsL, mem_vertsL]
  constructor
  · rintro ⟨k, hk, hx⟩
    rcases List.mem_append.1 hk with hk | hk
    · exact Or.inl ⟨k, hk, hx⟩
    · exact Or.inr ⟨k, hk, hx⟩
  · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
    · exact ⟨k, List.mem_append_left _ hk, hx⟩
    · exact ⟨k, List.mem_append_right _ hk, hx⟩

theorem kid_verts_A {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) {m a b : RT} (hI : MergeI m a b)
    (hag : a.verts ∩ B = b.verts ∩ B) (hbU : b.verts ⊆ Ub) {v : ℕ} (hv : v ∈ Ua) (hvm : v ∈ m.verts) :
    v ∈ a.verts := by
  rw [hI.verts] at hvm
  rcases Finset.mem_union.1 hvm with h | h
  · exact h
  · have hvB : v ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨hv, hbU h⟩
    have : v ∈ b.verts ∩ B := Finset.mem_inter.2 ⟨h, hvB⟩
    rw [← hag] at this
    exact (Finset.mem_inter.1 this).1

theorem kid_verts_B {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) {m a b : RT} (hI : MergeI m a b)
    (hag : a.verts ∩ B = b.verts ∩ B) (haU : a.verts ⊆ Ua) {v : ℕ} (hv : v ∈ Ub) (hvm : v ∈ m.verts) :
    v ∈ b.verts := by
  rw [hI.verts] at hvm
  rcases Finset.mem_union.1 hvm with h | h
  · have hvB : v ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨haU h, hv⟩
    have : v ∈ a.verts ∩ B := Finset.mem_inter.2 ⟨h, hvB⟩
    rw [hag] at this
    exact (Finset.mem_inter.1 this).1
  · exact h

/-- The last node of a merged chain. -/
theorem claim_last {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j : ℕ}
    (hi : i < nA.length) (hj : j < nB.length) (hil : ¬ (i + 1 < nA.length)) (hjl : ¬ (j + 1 < nB.length))
    (b1 b2 : Bool) {T : RT}
    (hT : T = RT.node (cbag nA i ∪ cbag nB j)
        ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ kMT)) :
    T.Conn ∧ T.rootBag = cbag nA i ∪ cbag nB j ∧
    (∀ x, x ∈ T.verts ↔ x ∈ PA nA kAT i b1 ∨ x ∈ PA nB kBT j b2) ∧
    (∀ X, (X = cbag nA i ∨ (b1 = true ∧ ∃ J ∈ cjunk nA i, X ∈ J.bags) ∨ ∃ K ∈ succL nA kAT i, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) ∧
    (∀ X, (X = cbag nB j ∨ (b2 = true ∧ ∃ J ∈ cjunk nB j, X ∈ J.bags) ∨ ∃ K ∈ succL nB kBT j, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) := by
  subst hT
  obtain ⟨hAc, hAk, hAr, hAp⟩ := local_facts hi (conn_drop ctx.Aconn i hi)
  obtain ⟨hBc, hBk, hBr, hBp⟩ := local_facts hj (conn_drop ctx.Bconn j hj)
  have hsA : succL nA kAT i = kAT := succL_of_last hil
  have hsB : succL nB kBT j = kBT := succL_of_last hjl
  rw [hsA] at hAk hAr hAp
  rw [hsB] at hBk hBr hBp
  have hmA : nA[i] ∈ nA := List.getElem_mem hi
  have hmB : nB[j] ∈ nB := List.getElem_mem hj
  have hXA : cbag nA i ⊆ Ua := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).1
  have hAB : cbag nA i ∩ B = S := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).2
  have hXB : cbag nB j ⊆ Ub := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).1
  have hBB : cbag nB j ∩ B = S := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).2
  have hjA : ∀ J ∈ cjunk nA i, J.verts ⊆ Ua ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hi]; exact fun J hJ => ctx.Ajunk _ hmA J hJ
  have hjB : ∀ J ∈ cjunk nB j, J.verts ⊆ Ub ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hj]; exact fun J hJ => ctx.Bjunk _ hmB J hJ
  have hcisub : (if b1 = true then cjunk nA i else []).Sublist (cjunk nA i) := sub_ite b1 _
  have hcjsub : (if b2 = true then cjunk nB j else []).Sublist (cjunk nB j) := sub_ite b2 _
  have hSA : S ⊆ cbag nA i := by rw [← hAB]; exact Finset.inter_subset_left
  have hSB : S ⊆ cbag nB j := by rw [← hBB]; exact Finset.inter_subset_left
  have hconn : (RT.node (cbag nA i ∪ cbag nB j)
      ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ kMT)).Conn := by
    apply conn_merged_node (B := B) (Ua := Ua) (Ub := Ub) (S := S) ctx.hU hXA hXB hAB hBB
    · exact fun J hJ => hAc J (hcisub.subset hJ)
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).1
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).2
    · exact fun J hJ => hAr J (List.mem_append_left _ (hcisub.subset hJ))
    · exact List.Pairwise.sublist hcisub (List.pairwise_append.1 hAp).1
    · exact fun J hJ => hBc J (hcjsub.subset hJ)
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).1
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).2
    · exact fun J hJ => hBr J (List.mem_append_left _ (hcjsub.subset hJ))
    · exact List.Pairwise.sublist hcjsub (List.pairwise_append.1 hBp).1
    · -- successors are connected
      intro K hK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      exact hP.1.conn
    · intro K hK v hv hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hva := kid_verts_A ctx.hU hP.1 hP.2 (ctx.Bkid b hb) (hXA hv) hvK
      have := hAr a (List.mem_append_right _ ha) v hv hva
      rw [hP.1.root]; exact Finset.mem_union_left _ this
    · intro K hK v hv hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hvb := kid_verts_B ctx.hU hP.1 hP.2 (ctx.Akid a ha) (hXB hv) hvK
      have := hBr b (List.mem_append_right _ hb) v hv hvb
      rw [hP.1.root]; exact Finset.mem_union_right _ this
    · intro J hJ K hK v hvJ hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hJ' := hcisub.subset hJ
      by_cases hvUa : v ∈ Ua
      · have hva := kid_verts_A ctx.hU hP.1 hP.2 (ctx.Bkid b hb) hvUa hvK
        exact (List.pairwise_append.1 hAp).2.2 J hJ' a ha v hvJ hva
      · exact absurd ((hjA J hJ').1 hvJ) hvUa
    · intro J hJ K hK v hvJ hvK
      obtain ⟨a, ha, b, hb, hP⟩ := F3.mem_mid ctx.kids K hK
      have hJ' := hcjsub.subset hJ
      have hvUb := (hjB J hJ').1 hvJ
      have hvb := kid_verts_B ctx.hU hP.1 hP.2 (ctx.Akid a ha) hvUb hvK
      exact (List.pairwise_append.1 hBp).2.2 J hJ' b hb v hvJ hvb
    · -- pairwise successors
      apply F3.pairwise (P := fun KM KA KB => MergeI KM KA KB ∧ KA.verts ∩ B = KB.verts ∩ B)
        (RA := fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag nA i)
        (RB := fun k1 k2 => ∀ v, v ∈ k1.verts → v ∈ k2.verts → v ∈ cbag nB j) ctx.kids _
        (List.pairwise_append.1 hAp).2.1 (List.pairwise_append.1 hBp).2.1
      intro m1 hm1 a1 ha1 b1 hb1 m2 hm2 a2 ha2 b2 hb2 P1 P2 R1 R2 v hv1 hv2
      have hs1 : v ∈ Ua ∨ v ∈ Ub := by
        rw [P1.1.verts] at hv1
        rcases Finset.mem_union.1 hv1 with h | h
        · exact Or.inl (ctx.Akid a1 ha1 h)
        · exact Or.inr (ctx.Bkid b1 hb1 h)
      rcases hs1 with hUa | hUb
      · have h1 := kid_verts_A ctx.hU P1.1 P1.2 (ctx.Bkid b1 hb1) hUa hv1
        have h2 := kid_verts_A ctx.hU P2.1 P2.2 (ctx.Bkid b2 hb2) hUa hv2
        exact Finset.mem_union_left _ (R1 v h1 h2)
      · have h1 := kid_verts_B ctx.hU P1.1 P1.2 (ctx.Akid a1 ha1) hUb hv1
        have h2 := kid_verts_B ctx.hU P2.1 P2.2 (ctx.Akid a2 ha2) hUb hv2
        exact Finset.mem_union_right _ (R2 v h1 h2)
  refine ⟨hconn, rfl, ?_, ?_, ?_⟩
  · intro x
    rw [RT.verts_node, ← mem_vertsL, mem_vertsL_append, mem_vertsL_append, mem_vertsL_ite, mem_vertsL_ite,
      vertsL_kids ctx, mem_PA, mem_PA, hsA, hsB]
    simp only [Finset.mem_union]
    tauto
  · intro X hX
    rcases hX with hX | ⟨hb1, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_left
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb1, if_true, List.mem_append]
      exact Or.inl (Or.inl hJ)
    · rw [hsA] at hK
      obtain ⟨m, hm, b, hb, hP⟩ := F3.mem_left ctx.kids K hK
      obtain ⟨Y, hY, hXY⟩ := hP.1.bagsA X hX
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨m, List.mem_append_right _ hm, hY⟩), hXY⟩
  · intro X hX
    rcases hX with hX | ⟨hb2, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_right
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb2, if_true, List.mem_append]
      exact Or.inl (Or.inr hJ)
    · rw [hsB] at hK
      obtain ⟨m, hm, a, ha, hP⟩ := F3.mem_right ctx.kids K hK
      obtain ⟨Y, hY, hXY⟩ := hP.1.bagsB X hX
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨m, List.mem_append_right _ hm, hY⟩), hXY⟩

theorem mem_ite_empty (b : Bool) (s : Finset ℕ) (x : ℕ) : x ∈ (if b = true then s else ∅) ↔ b = true ∧ x ∈ s := by
  cases b <;> simp

theorem logic_step (p1 p2 q1 q2 a b : Prop) :
    ((p1 ∨ p2) ∨ (q1 ∨ q2) ∨ a ∨ b) ↔ (((p1 ∨ q1) ∨ a) ∨ ((p2 ∨ q2) ∨ b)) := by tauto

/-- An inner node of a merged chain. -/
theorem claim_step {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) {i j i' j' : ℕ}
    (hi : i < nA.length) (hj : j < nB.length) (hi' : i' < nA.length) (hj' : j' < nB.length)
    (hst : LStep (i, j) (i', j')) (b1 b2 : Bool) {T T' : RT}
    (hC' : T'.Conn) (hR' : T'.rootBag = cbag nA i' ∪ cbag nB j')
    (hV' : ∀ x, x ∈ T'.verts ↔ x ∈ PA nA kAT i' (decide (i ≠ i')) ∨ x ∈ PA nB kBT j' (decide (j ≠ j')))
    (hCA' : ∀ X, (X = cbag nA i' ∨ (decide (i ≠ i') = true ∧ ∃ J ∈ cjunk nA i', X ∈ J.bags) ∨
      ∃ K ∈ succL nA kAT i', X ∈ K.bags) → ∃ Y ∈ T'.bags, X ⊆ Y)
    (hCB' : ∀ X, (X = cbag nB j' ∨ (decide (j ≠ j') = true ∧ ∃ J ∈ cjunk nB j', X ∈ J.bags) ∨
      ∃ K ∈ succL nB kBT j', X ∈ K.bags) → ∃ Y ∈ T'.bags, X ⊆ Y)
    (hT : T = RT.node (cbag nA i ∪ cbag nB j)
        ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ [T'])) :
    T.Conn ∧ T.rootBag = cbag nA i ∪ cbag nB j ∧
    (∀ x, x ∈ T.verts ↔ x ∈ PA nA kAT i b1 ∨ x ∈ PA nB kBT j b2) ∧
    (∀ X, (X = cbag nA i ∨ (b1 = true ∧ ∃ J ∈ cjunk nA i, X ∈ J.bags) ∨ ∃ K ∈ succL nA kAT i, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) ∧
    (∀ X, (X = cbag nB j ∨ (b2 = true ∧ ∃ J ∈ cjunk nB j, X ∈ J.bags) ∨ ∃ K ∈ succL nB kBT j, X ∈ K.bags) →
      ∃ Y ∈ T.bags, X ⊆ Y) := by
  subst hT
  have hAi : i' = i ∨ i' = i + 1 := by
    rcases hst with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only at h1 <;> omega
  have hBj : j' = j ∨ j' = j + 1 := by
    rcases hst with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp only at h2 <;> omega
  obtain ⟨hAc, hAk, hAr, hAp⟩ := local_facts hi (conn_drop ctx.Aconn i hi)
  obtain ⟨hBc, hBk, hBr, hBp⟩ := local_facts hj (conn_drop ctx.Bconn j hj)
  obtain ⟨hSA1, hSA2⟩ := side_conn hi hi' hAi hAr hAp
  obtain ⟨hSB1, hSB2⟩ := side_conn hj hj' hBj hBr hBp
  have hmA : nA[i] ∈ nA := List.getElem_mem hi
  have hmB : nB[j] ∈ nB := List.getElem_mem hj
  have hXA : cbag nA i ⊆ Ua := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).1
  have hAB : cbag nA i ∩ B = S := by rw [cbag_mem hi]; exact (ctx.Abag _ hmA).2
  have hXB : cbag nB j ⊆ Ub := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).1
  have hBB : cbag nB j ∩ B = S := by rw [cbag_mem hj]; exact (ctx.Bbag _ hmB).2
  have hjA : ∀ J ∈ cjunk nA i, J.verts ⊆ Ua ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hi]; exact fun J hJ => ctx.Ajunk _ hmA J hJ
  have hjB : ∀ J ∈ cjunk nB j, J.verts ⊆ Ub ∧ J.verts ∩ B ⊆ S := by
    rw [cjunk_mem hj]; exact fun J hJ => ctx.Bjunk _ hmB J hJ
  have hcisub : (if b1 = true then cjunk nA i else []).Sublist (cjunk nA i) := sub_ite b1 _
  have hcjsub : (if b2 = true then cjunk nB j else []).Sublist (cjunk nB j) := sub_ite b2 _
  have hPAsub : PA nA kAT i' (decide (i ≠ i')) ⊆ Ua :=
    PA_sub_U (fun x hx => (ctx.Abag x hx).1) (fun x hx J hJ => (ctx.Ajunk x hx J hJ).1) ctx.Akid hi' _
  have hPBsub : PA nB kBT j' (decide (j ≠ j')) ⊆ Ub :=
    PA_sub_U (fun x hx => (ctx.Bbag x hx).1) (fun x hx J hJ => (ctx.Bjunk x hx J hJ).1) ctx.Bkid hj' _
  -- a vertex of `T'` in `Ua` lies in the `A`-part, one in `Ub` lies in the `B`-part
  have hToA : ∀ v ∈ Ua, v ∈ T'.verts → v ∈ PA nA kAT i' (decide (i ≠ i')) := by
    intro v hv hvT
    rcases (hV' v).1 hvT with h | h
    · exact h
    · have hvB : v ∈ B := by rw [← ctx.hU]; exact Finset.mem_inter.2 ⟨hv, hPBsub h⟩
      exact PA_cross ctx hi' hj' _ _ v hvB h
  have hToB : ∀ v ∈ Ub, v ∈ T'.verts → v ∈ PA nB kBT j' (decide (j ≠ j')) := by
    intro v hv hvT
    rcases (hV' v).1 hvT with h | h
    · have hvB : v ∈ B := by rw [← ctx.hU]; exact Finset.mem_inter.2 ⟨hPAsub h, hv⟩
      exact PB_cross ctx hi' hj' _ _ v hvB h
    · exact h
  have hconn : (RT.node (cbag nA i ∪ cbag nB j)
      ((if b1 = true then cjunk nA i else []) ++ (if b2 = true then cjunk nB j else []) ++ [T'])).Conn := by
    apply conn_merged_node (B := B) (Ua := Ua) (Ub := Ub) (S := S) ctx.hU hXA hXB hAB hBB
    · exact fun J hJ => hAc J (hcisub.subset hJ)
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).1
    · exact fun J hJ => (hjA J (hcisub.subset hJ)).2
    · exact fun J hJ => hAr J (List.mem_append_left _ (hcisub.subset hJ))
    · exact List.Pairwise.sublist hcisub (List.pairwise_append.1 hAp).1
    · exact fun J hJ => hBc J (hcjsub.subset hJ)
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).1
    · exact fun J hJ => (hjB J (hcjsub.subset hJ)).2
    · exact fun J hJ => hBr J (List.mem_append_left _ (hcjsub.subset hJ))
    · exact List.Pairwise.sublist hcjsub (List.pairwise_append.1 hBp).1
    · intro K hK; rw [List.mem_singleton] at hK; subst hK; exact hC'
    · intro K hK v hv hvK
      rw [List.mem_singleton] at hK; subst hK
      have := hSA1 v hv (hToA v (hXA hv) hvK)
      rw [hR']; exact Finset.mem_union_left _ this
    · intro K hK v hv hvK
      rw [List.mem_singleton] at hK; subst hK
      have := hSB1 v hv (hToB v (hXB hv) hvK)
      rw [hR']; exact Finset.mem_union_right _ this
    · intro J hJ K hK v hvJ hvK
      rw [List.mem_singleton] at hK; subst hK
      have hJ' := hcisub.subset hJ
      exact hSA2 J hJ' v hvJ (hToA v ((hjA J hJ').1 hvJ) hvK)
    · intro J hJ K hK v hvJ hvK
      rw [List.mem_singleton] at hK; subst hK
      have hJ' := hcjsub.subset hJ
      exact hSB2 J hJ' v hvJ (hToB v ((hjB J hJ').1 hvJ) hvK)
    · exact List.pairwise_singleton _ _
  refine ⟨hconn, rfl, ?_, ?_, ?_⟩
  · intro x
    rw [RT.verts_node, ← mem_vertsL, mem_vertsL_append, mem_vertsL_append, mem_vertsL_ite, mem_vertsL_ite,
      PA_step hi' hAi b1, PA_step hj' hBj b2]
    simp only [mem_vertsL, List.mem_singleton, exists_eq_left, Finset.mem_union, mem_ite_empty]
    rw [hV' x]
    exact logic_step _ _ _ _ _ _
  · intro X hX
    rcases hX with hX | ⟨hb1, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_left
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb1, if_true, List.mem_append]
      exact Or.inl (Or.inl hJ)
    · obtain ⟨Y, hY, hXY⟩ := hCA' X (side_bags hi hi' hAi K hK X hX)
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨T', by simp, hY⟩), hXY⟩
  · intro X hX
    rcases hX with hX | ⟨hb2, J, hJ, hX⟩ | ⟨K, hK, hX⟩
    · refine ⟨cbag nA i ∪ cbag nB j, (RT.bags_node _ _).2 (Or.inl rfl), ?_⟩
      rw [hX]; exact Finset.subset_union_right
    · refine ⟨X, (RT.bags_node _ _).2 (Or.inr ⟨J, ?_, hX⟩), Finset.Subset.refl _⟩
      simp only [hb2, if_true, List.mem_append]
      exact Or.inl (Or.inr hJ)
    · obtain ⟨Y, hY, hXY⟩ := hCB' X (side_bags hj hj' hBj K hK X hX)
      exact ⟨Y, (RT.bags_node _ _).2 (Or.inr ⟨T', by simp, hY⟩), hXY⟩

/-! ## the induction along the path -/

def nw1 (prev : Option (ℕ × ℕ)) (i : ℕ) : Bool := prev.elim true (fun p => decide (p.1 ≠ i))

def nw2 (prev : Option (ℕ × ℕ)) (j : ℕ) : Bool := prev.elim true (fun p => decide (p.2 ≠ j))

theorem mergeChain_cons (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j : ℕ) (rest : List (ℕ × ℕ)) :
    mergeChain na nb prev ((i, j) :: rest) =
      ⟨cbag na i ∪ cbag nb j, (if nw1 prev i = true then cjunk na i else []) ++
        (if nw2 prev j = true then cjunk nb j else [])⟩ :: mergeChain na nb (some (i, j)) rest := rfl

theorem chainToRT_merge_last (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j : ℕ) (K : List RT) :
    AR.chainToRT (mergeChain na nb prev [(i, j)]) K =
      RT.node (cbag na i ∪ cbag nb j)
        ((if nw1 prev i = true then cjunk na i else []) ++ (if nw2 prev j = true then cjunk nb j else []) ++ K) := by
  rw [mergeChain_cons]
  rfl

theorem chainToRT_merge_cons (na nb : List CNode) (prev : Option (ℕ × ℕ)) (i j i' j' : ℕ)
    (rest : List (ℕ × ℕ)) (K : List RT) :
    AR.chainToRT (mergeChain na nb prev ((i, j) :: (i', j') :: rest)) K =
      RT.node (cbag na i ∪ cbag nb j)
        ((if nw1 prev i = true then cjunk na i else []) ++ (if nw2 prev j = true then cjunk nb j else []) ++
          [AR.chainToRT (mergeChain na nb (some (i, j)) ((i', j') :: rest)) K]) := by
  rw [mergeChain_cons na nb prev i j ((i', j') :: rest), mergeChain_cons na nb (some (i, j)) i' j' rest]
  rfl

theorem chain_claim {B Ua Ub S : Finset ℕ} {nA nB : List CNode} {kAT kBT kMT : List RT}
    (ctx : MergeCtx B Ua Ub S nA nB kAT kBT kMT) :
    ∀ (Q : List (ℕ × ℕ)) (i j : ℕ) (prev : Option (ℕ × ℕ)),
      Q.head? = some (i, j) → Q.getLast? = some (nA.length - 1, nB.length - 1) → Q.IsChain LStep →
      (∀ p, prev = some p → LStep p (i, j)) → i < nA.length → j < nB.length →
      ∀ T, T = AR.chainToRT (mergeChain nA nB prev Q) kMT →
        T.Conn ∧ T.rootBag = cbag nA i ∪ cbag nB j ∧
        (∀ x, x ∈ T.verts ↔ x ∈ PA nA kAT i (nw1 prev i) ∨ x ∈ PA nB kBT j (nw2 prev j)) ∧
        (∀ X, (X = cbag nA i ∨ (nw1 prev i = true ∧ ∃ J ∈ cjunk nA i, X ∈ J.bags) ∨
          ∃ K ∈ succL nA kAT i, X ∈ K.bags) → ∃ Y ∈ T.bags, X ⊆ Y) ∧
        (∀ X, (X = cbag nB j ∨ (nw2 prev j = true ∧ ∃ J ∈ cjunk nB j, X ∈ J.bags) ∨
          ∃ K ∈ succL nB kBT j, X ∈ K.bags) → ∃ Y ∈ T.bags, X ⊆ Y) := by
  intro Q
  induction Q with
  | nil => intro i j prev h; simp at h
  | cons q rest ih =>
    intro i j prev hh hl hc hp hi hj T hT
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
      rw [chainToRT_merge_last] at hT
      exact claim_last ctx hi hj (by omega) (by omega) _ _ hT
    | cons q' rest' =>
      obtain ⟨i', j'⟩ := q'
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons] at hl
      have hlast := chain_le_last rest' (i', j') hc.2 _ (by rw [hl]; rfl)
      simp only at hlast
      have hi' : i' < nA.length := by omega
      have hj' : j' < nB.length := by omega
      rw [chainToRT_merge_cons] at hT
      have IH := ih i' j' (some (i, j)) rfl hl hc.2 (by intro p hp; simp only [Option.some.injEq] at hp; subst hp; exact hc.1)
        hi' hj' _ rfl
      obtain ⟨hC', hR', hV', hCA', hCB'⟩ := IH
      have e1 : nw1 (some (i, j)) i' = decide (i ≠ i') := rfl
      have e2 : nw2 (some (i, j)) j' = decide (j ≠ j') := rfl
      rw [e1, e2] at hV'
      rw [e1] at hCA'
      rw [e2] at hCB'
      exact claim_step ctx hi hj hi' hj' hc.1 _ _ hC' hR' hV' hCA' hCB' hT

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeIface` -/

section

/-!
# The interface of a merged run (C3)

`merge_interface`: if `mergeAR A A' c = some M` for two canonical analyses `A`, `A'` of tree decompositions of graphs on
`Ua`, `Ub` with `Ua ∩ Ub = B` and `c` a join option of their characteristics, then `M.toRT` is connected, has the
union of the vertex sets and root bags, and contains (a superset of) every bag of `A.toRT` and `A'.toRT`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## vertices and bags of a chain -/

theorem verts_chainToRT_cons (a : CNode) (r : List CNode) (K : List RT) (x : ℕ) :
    x ∈ (AR.chainToRT (a :: r) K).verts ↔
      x ∈ a.bag ∨ (∃ J ∈ a.junk, x ∈ J.verts) ∨ x ∈ (AR.chainToRT r K).verts := by
  cases r with
  | nil =>
    rw [AR.chainToRT, RT.verts_node, AR.chainToRT, RT.verts_node]
    simp only [List.mem_append, Finset.notMem_empty, false_or]
    constructor
    · rintro (h | ⟨k, hk | hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
      · exact Or.inr (Or.inr ⟨k, hk, hx⟩)
    · rintro (h | ⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, Or.inl hk, hx⟩
      · exact Or.inr ⟨k, Or.inr hk, hx⟩
  | cons b r =>
    rw [AR.chainToRT, RT.verts_node]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | ⟨k, hk | rfl, hx⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, hk, hx⟩)
      · exact Or.inr (Or.inr hx)
    · rintro (h | ⟨k, hk, hx⟩ | hx)
      · exact Or.inl h
      · exact Or.inr ⟨k, Or.inl hk, hx⟩
      · exact Or.inr ⟨_, Or.inr rfl, hx⟩

theorem mem_verts_chainToRT (K : List RT) : ∀ (n : List CNode) (x : ℕ),
    x ∈ (AR.chainToRT n K).verts ↔ (∃ y ∈ n, x ∈ y.bag) ∨ (∃ y ∈ n, ∃ J ∈ y.junk, x ∈ J.verts) ∨
      ∃ K' ∈ K, x ∈ K'.verts := by
  intro n
  induction n with
  | nil => intro x; simp [AR.chainToRT, RT.verts_node]
  | cons a r ih =>
    intro x
    rw [verts_chainToRT_cons, ih x]
    constructor
    · rintro (h | ⟨J, hJ, hx⟩ | ⟨y, hy, hxy⟩ | ⟨y, hy, hx⟩ | h)
      · exact Or.inl ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, J, hJ, hx⟩)
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
      · obtain ⟨J, hJ, hxJ⟩ := hx
        exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, J, hJ, hxJ⟩)
      · exact Or.inr (Or.inr h)
    · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | h)
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl hxy
        · exact Or.inr (Or.inr (Or.inl ⟨y, hy, hxy⟩))
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inr (Or.inl ⟨J, hJ, hxJ⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, J, hJ, hxJ⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## `B`-vertices of the profile and the analysis -/

theorem verts_prof (B : Finset ℕ) : ∀ t : RT, CT.verts (RT.prof B t) = t.verts ∩ B := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    rw [RT.prof_node]
    ext x
    simp only [CT.mem_verts, Finset.mem_inter, RT.verts_node, List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
      · exact ⟨Or.inl h.1, h.2⟩
      · rw [ih k hk, Finset.mem_inter] at hx
        exact ⟨Or.inr ⟨k, hk, hx.1⟩, hx.2⟩
    · rintro ⟨h | ⟨k, hk, hx⟩, hxB⟩
      · exact Or.inl ⟨h, hxB⟩
      · exact Or.inr ⟨_, ⟨k, hk, rfl⟩, by rw [ih k hk]; exact Finset.mem_inter.2 ⟨hx, hxB⟩⟩

theorem verts_char (B : Finset ℕ) (t : RT) : CT.verts (t.char B) = t.verts ∩ B := by
  unfold RT.char; rw [verts_norm, verts_prof]

/-- Junk contains no `B`-vertex outside the label. -/
theorem verts_inter_B_of_Jk {B S : Finset ℕ} {J : RT} (h : Jk B S J) : J.verts ∩ B ⊆ S := by
  intro v hv
  have h1 : v ∈ CT.verts (J.char B) := by rw [verts_char]; exact hv
  rw [char_eq_charF] at h1
  obtain ⟨hleaf, hsub⟩ := h
  cases hA : analyze B J with
  | run S' c ks =>
    rw [hA] at hleaf hsub h1
    simp only [AR.isLeaf, AR.kids, List.isEmpty_iff] at hleaf
    subst hleaf
    simp only [AR.charF_run, List.map_nil, CT.mem_verts] at h1
    simp only [AR.S] at hsub
    rcases h1 with h1 | ⟨k, hk, _⟩
    · exact hsub h1
    · simp at hk

/-- `B`-vertices of a canonical analysis are those of its labels. -/
theorem toRT_verts_inter_B (B : Finset ℕ) (f : Finset ℕ → ℕ) : ∀ r : AR, Canon B r →
    ∀ x, (x ∈ (AR.toRT r).verts ∧ x ∈ B) ↔ x ∈ CT.verts (AR.charF f r) := by
  intro r
  induction r using AR.ind with
  | _ S c ks ih =>
    intro h x
    rw [canon_run] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [AR.toRT_run, mem_verts_chainToRT, AR.charF_run, CT.mem_verts]
    simp only [List.mem_map]
    have hS : ∀ y ∈ c, y.bag ∩ B = S := fun y hy => (h2 y hy).1
    constructor
    · rintro ⟨(⟨y, hy, hxy⟩ | ⟨y, hy, J, hJ, hxJ⟩ | ⟨K', ⟨k, hk, rfl⟩, hxk⟩), hxB⟩
      · left; rw [← hS y hy]; exact Finset.mem_inter.2 ⟨hxy, hxB⟩
      · left
        exact verts_inter_B_of_Jk ((h2 y hy).2 J hJ) (Finset.mem_inter.2 ⟨hxJ, hxB⟩)
      · right
        exact ⟨_, ⟨k, hk, rfl⟩, (ih k hk (h7 k hk) x).1 ⟨hxk, hxB⟩⟩
    · rintro (hx | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil c h1
        have : x ∈ y.bag ∩ B := by rw [hS y hy]; exact hx
        exact ⟨Or.inl ⟨y, hy, (Finset.mem_inter.1 this).1⟩, (Finset.mem_inter.1 this).2⟩
      · obtain ⟨hv, hB⟩ := (ih k hk (h7 k hk) x).2 hx
        exact ⟨Or.inr (Or.inr ⟨_, ⟨k, hk, rfl⟩, hv⟩), hB⟩

/-! ## the joined runs have the same labels -/

mutual
theorem joinC_verts_aux_rec (kmax : ℕ) : ∀ (a b c : CT), c ∈ joinC kmax a b → CT.verts a = CT.verts b
  | node S y ks, node S' y' ks', c, h => by
    obtain ⟨rfl, hl, d, kk, rfl, hkk, hd⟩ := joinC_inv h
    have := joinKids_verts_aux_rec kmax ks ks' kk hkk
    simp only [CT.verts, this]
theorem joinKids_verts_aux_rec (kmax : ℕ) : ∀ (ks ks' : List CT) (kk : List CT),
    kk ∈ joinKids kmax ks ks' → CT.vertsL ks = CT.vertsL ks'
  | [], [], _, _ => rfl
  | k :: ks, k' :: ks', kk, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, kk', hkk', rfl⟩ := h
    have h1 := joinC_verts_aux_rec kmax k k' c hc
    have h2 := joinKids_verts_aux_rec kmax ks ks' kk' hkk'
    simp only [CT.vertsL, h1, h2]
  | [], _ :: _, _, h => by simp [joinKids] at h
  | _ :: _, [], _, h => by simp [joinKids] at h
end

theorem joinC_verts_aux_pair : (type_of% @joinC_verts_aux_rec) ∧ (type_of% @joinKids_verts_aux_rec) :=
  ⟨@joinC_verts_aux_rec, @joinKids_verts_aux_rec⟩

theorem joinC_verts_aux : type_of% @joinC_verts_aux_rec := joinC_verts_aux_pair.1

/-! ## the package of an analysis of a tree decomposition -/

mutual
/-- `r` is connected, lives on `U`, and so do its kids. -/
def Pkg (U : Finset ℕ) : AR → Prop
  | .run S c ks => (AR.toRT (.run S c ks)).Conn ∧ (AR.toRT (.run S c ks)).verts ⊆ U ∧ PkgL U ks
def PkgL (U : Finset ℕ) : List AR → Prop
  | [] => True
  | k :: ks => Pkg U k ∧ PkgL U ks
end

theorem pkgL_iff (U : Finset ℕ) : ∀ ks : List AR, PkgL U ks ↔ ∀ k ∈ ks, Pkg U k
  | [] => by simp [PkgL]
  | k :: ks => by simp [PkgL, pkgL_iff U ks]

theorem pkg_run (U : Finset ℕ) (S : Finset ℕ) (c : List CNode) (ks : List AR) :
    Pkg U (.run S c ks) ↔ (AR.toRT (.run S c ks)).Conn ∧ (AR.toRT (.run S c ks)).verts ⊆ U ∧ ∀ k ∈ ks, Pkg U k := by
  simp only [Pkg, pkgL_iff]

theorem pkg_kids {U : Finset ℕ} {r : AR} (h : Pkg U r) : ∀ k ∈ r.kids, Pkg U k := by
  cases r with
  | run S c ks => exact ((pkg_run U S c ks).1 h).2.2

theorem pkg_intro {U : Finset ℕ} {r : AR} (h1 : (AR.toRT r).Conn) (h2 : (AR.toRT r).verts ⊆ U)
    (h3 : ∀ k ∈ r.kids, Pkg U k) : Pkg U r := by
  cases r with
  | run S c ks => exact (pkg_run U S c ks).2 ⟨h1, h2, h3⟩

theorem mkNode_kids_pkg {U : Finset ℕ} (S X : Finset ℕ) (junk : List RT) (core : List AR)
    (hcore : ∀ r ∈ core, Pkg U r) : ∀ k ∈ (mkNode S X junk core).kids, Pkg U k := by
  rcases core with _ | ⟨k, _ | ⟨k2, t⟩⟩
  · simp [mkNode, AR.kids]
  · simp only [mkNode]
    have hk := hcore k (by simp)
    obtain ⟨S', c, ks⟩ := k
    by_cases h : S' = S
    · subst h
      simp only [AR.S, if_true, AR.kids]
      exact fun k' hk' => pkg_kids hk k' hk'
    · have : (AR.run S' c ks).S ≠ S := h
      simp only [this, if_false, AR.kids]
      intro k' hk'
      simp only [List.mem_singleton] at hk'
      subst hk'; exact hk
  · simp only [mkNode, AR.kids]
    intro k' hk'
    exact hcore k' (mem_sortAR.1 hk')

theorem pkg_analyze (B U : Finset ℕ) : ∀ t : RT, t.Conn → t.verts ⊆ U → Pkg U (analyze B t) := by
  intro t
  induction t using RT.ind with
  | _ X ks ih =>
    intro hc hv
    rw [analyze_node_shape]
    have hcore : ∀ r ∈ ((ks.filter (fun k => !prunedB (X ∩ B) (analyze B k))).map (analyze B)), Pkg U r := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
      have hk1 := (List.mem_filter.1 hk).1
      obtain ⟨h1, -, -⟩ := (RT.conn_node_iff X ks).1 hc
      refine ih k hk1 (h1 k hk1) (fun x hx => hv ?_)
      rw [RT.verts_node]; exact Or.inr ⟨k, hk1, hx⟩
    have hkids := mkNode_kids_pkg (U := U) (X ∩ B) X (ks.filter (fun k => prunedB (X ∩ B) (analyze B k))) _ hcore
    refine pkg_intro ?_ ?_ hkids
    · have := conn_toRT_analyze B (.node X ks) hc
      rwa [analyze_node_shape] at this
    · have := verts_toRT_analyze B (.node X ks)
      rw [analyze_node_shape] at this
      rw [this]; exact hv

/-! ## the merged run -/

theorem chainToRT_facts (K : List RT) : ∀ n : List CNode, (∀ y ∈ n, y.bag ⊆ (AR.chainToRT n K).verts) ∧
    (∀ y ∈ n, ∀ J ∈ y.junk, J.verts ⊆ (AR.chainToRT n K).verts) ∧ (∀ K' ∈ K, K'.verts ⊆ (AR.chainToRT n K).verts) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro y hy x hx
    rw [mem_verts_chainToRT]; exact Or.inl ⟨y, hy, hx⟩
  · intro y hy J hJ x hx
    rw [mem_verts_chainToRT]; exact Or.inr (Or.inl ⟨y, hy, J, hJ, hx⟩)
  · intro K' hK' x hx
    rw [mem_verts_chainToRT]; exact Or.inr (Or.inr ⟨K', hK', hx⟩)

theorem kids_iface {B Ua Ub : Finset ℕ} (kmax : ℕ) :
    ∀ (kA kB : List AR) (kk : List CT) (kM : List AR),
    (∀ a ∈ kA, ∀ (b : AR) (t : CT) (m : AR), Canon B a → Canon B b → Pkg Ua a → Pkg Ub b →
      t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b) → mergeAR a b t = some m →
      MergeI (AR.toRT m) (AR.toRT a) (AR.toRT b)) →
    (∀ a ∈ kA, Canon B a ∧ Pkg Ua a) → (∀ b ∈ kB, Canon B b ∧ Pkg Ub b) →
    F4 (fun a b t m => mergeAR a b t = some m) kA kB kk kM →
    F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB kk →
    F3 (fun KM KA KB => MergeI KM KA KB ∧ KA.verts ∩ B = KB.verts ∩ B)
      (kM.map AR.toRT) (kA.map AR.toRT) (kB.map AR.toRT) := by
  intro kA
  induction kA with
  | nil =>
    intro kB kk kM _ _ _ h4 h3
    cases kB <;> cases kk <;> cases kM <;> simp_all [F4, F3]
  | cons a kA ih =>
    intro kB kk kM hih hca hcb h4 h3
    cases kB with
    | nil => cases kk <;> cases kM <;> simp [F4] at h4
    | cons b kB =>
      cases kk with
      | nil => simp [F4] at h4
      | cons t kk =>
        cases kM with
        | nil => simp [F4] at h4
        | cons m kM =>
          refine ⟨⟨?_, ?_⟩, ih kB kk kM (fun a' ha' => hih a' (List.mem_cons_of_mem _ ha'))
            (fun a' ha' => hca a' (List.mem_cons_of_mem _ ha'))
            (fun b' hb' => hcb b' (List.mem_cons_of_mem _ hb')) h4.2 h3.2⟩
          · exact hih a (by simp) b t m (hca a (by simp)).1 (hcb b (by simp)).1 (hca a (by simp)).2
              (hcb b (by simp)).2 h3.1 h4.1
          · have e1 := toRT_verts_inter_B B Finset.card a (hca a (by simp)).1
            have e2 := toRT_verts_inter_B B Finset.card b (hcb b (by simp)).1
            have e3 := joinC_verts_aux kmax _ _ t h3.1
            ext x
            simp only [Finset.mem_inter]
            rw [e1 x, e2 x, e3]

theorem bags_chain_zero {n : List CNode} {K : List RT} (hn : n ≠ []) (X : Finset ℕ)
    (hX : X ∈ (AR.chainToRT n K).bags) :
    X = cbag n 0 ∨ (∃ J ∈ cjunk n 0, X ∈ J.bags) ∨ ∃ K' ∈ succL n K 0, X ∈ K'.bags := by
  have hlen : 0 < n.length := List.length_pos_iff.2 hn
  have := chainToRT_drop n K hlen
  rw [List.drop_zero] at this
  rw [this, RT.bags_node] at hX
  rcases hX with hX | ⟨J, hJ, hX⟩
  · exact Or.inl hX
  · rcases List.mem_append.1 hJ with hJ | hJ
    · exact Or.inr (Or.inl ⟨J, hJ, hX⟩)
    · exact Or.inr (Or.inr ⟨J, hJ, hX⟩)

theorem verts_chain_zero {n : List CNode} {K : List RT} (hn : n ≠ []) (x : ℕ) :
    x ∈ (AR.chainToRT n K).verts ↔ x ∈ PA n K 0 true := by
  have hlen : 0 < n.length := List.length_pos_iff.2 hn
  have := verts_drop n K hlen x
  rw [List.drop_zero] at this
  rw [this, mem_PA, mem_vertsL, mem_vertsL]
  simp

theorem rootBag_chain_zero {n : List CNode} {K : List RT} (hn : n ≠ []) :
    (AR.chainToRT n K).rootBag = cbag n 0 := by
  have hlen : 0 < n.length := List.length_pos_iff.2 hn
  have := rootBag_chainToRT_drop n K hlen
  rwa [List.drop_zero] at this

/-- **The interface of a merged run.** -/
theorem merge_interface {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) (kmax : ℕ) :
    ∀ (A A' : AR) (c : CT) (M : AR), Canon B A → Canon B A' → Pkg Ua A → Pkg Ub A' →
      c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') →
      mergeAR A A' c = some M → MergeI (AR.toRT M) (AR.toRT A) (AR.toRT A') := by
  intro A
  induction A using AR.ind with
  | _ S nA kA ih =>
    intro A' c M hcA hcA' hpA hpA' hc hM
    obtain ⟨S', nB, kB⟩ := A'
    obtain ⟨T, ty, tk⟩ := c
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, hcd, hkk, hd⟩ := joinC_inv hc
    obtain ⟨rfl, rfl, rfl⟩ : T = S ∧ ty = d ∧ tk = kk := by
      simp only [node.injEq] at hcd; exact hcd
    subst hSS
    obtain ⟨Q, kM, hQ, hK, rfl⟩ := mergeAR_inv hM
    have hF4 := mergeKids_F4 kA kB tk kM hK
    have hF3 : F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB tk :=
      joinKids_F3 kmax (f := AR.charF Finset.card) (g := AR.charF Finset.card) kA kB tk
        (by simpa [AR.charFL_eq] using hkk)
    rw [canon_run] at hcA hcA'
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hcA
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := hcA'
    have hpA1 := (pkg_run Ua _ _ _).1 hpA
    have hpB1 := (pkg_run Ub _ _ _).1 hpA'
    have hkids := kids_iface (B := B) (Ua := Ua) (Ub := Ub) kmax kA kB tk kM
      (fun a ha b t m hca hcb hpa hpb ht hm => ih a ha b t m hca hcb hpa hpb ht hm)
      (fun a ha => ⟨hA7 a ha, hpA1.2.2 a ha⟩) (fun b hb => ⟨hB7 b hb, hpB1.2.2 b hb⟩) hF4 hF3
    rw [AR.toRT_run] at hpA1 hpB1
    have hfA := chainToRT_facts (kA.map AR.toRT) nA
    have hfB := chainToRT_facts (kB.map AR.toRT) nB
    have ctx : MergeCtx B Ua Ub T nA nB (kA.map AR.toRT) (kB.map AR.toRT) (kM.map AR.toRT) :=
      { hU := hU
        Abag := fun x hx => ⟨fun v hv => hpA1.2.1 (hfA.1 x hx hv), (hA2 x hx).1⟩
        Bbag := fun x hx => ⟨fun v hv => hpB1.2.1 (hfB.1 x hx hv), (hB2 x hx).1⟩
        Ajunk := fun x hx J hJ => ⟨fun v hv => hpA1.2.1 (hfA.2.1 x hx J hJ hv),
          verts_inter_B_of_Jk ((hA2 x hx).2 J hJ)⟩
        Bjunk := fun x hx J hJ => ⟨fun v hv => hpB1.2.1 (hfB.2.1 x hx J hJ hv),
          verts_inter_B_of_Jk ((hB2 x hx).2 J hJ)⟩
        Akid := fun K hK => fun v hv => hpA1.2.1 (hfA.2.2 K hK hv)
        Bkid := fun K hK => fun v hv => hpB1.2.1 (hfB.2.2 K hK hv)
        Aconn := hpA1.1
        Bconn := hpB1.1
        kids := hkids }
    obtain ⟨hpath1, hpath2, hpath3⟩ := (findPath_spec hQ).1
    have hnA : 0 < nA.length := List.length_pos_iff.2 hA1
    have hnB : 0 < nB.length := List.length_pos_iff.2 hB1
    have hclaim := chain_claim ctx Q 0 0 none (by simpa using hpath1)
      (by simpa using hpath2) hpath3 (by intro p hp; simp at hp) hnA hnB (AR.chainToRT (mergeChain nA nB none Q) (kM.map AR.toRT)) rfl
    obtain ⟨hC, hR, hV, hCA, hCB⟩ := hclaim
    have hrA : (AR.toRT (.run T nA kA)).rootBag = cbag nA 0 := by
      rw [AR.toRT_run]; exact rootBag_chain_zero hA1
    have hrB : (AR.toRT (.run T nB kB)).rootBag = cbag nB 0 := by
      rw [AR.toRT_run]; exact rootBag_chain_zero hB1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [AR.toRT_run]; exact hC
    · rw [AR.toRT_run] at *
      ext x
      rw [Finset.mem_union, hV x]
      rw [AR.toRT_run, verts_chain_zero hA1, AR.toRT_run, verts_chain_zero hB1]
      rfl
    · rw [hrA, hrB, AR.toRT_run]; exact hR
    · intro X hX
      rw [AR.toRT_run] at hX
      have hX' := bags_chain_zero hA1 X hX
      rw [AR.toRT_run]
      exact hCA X (by
        rcases hX' with h | ⟨J, hJ, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, J, hJ, h⟩)
        · exact Or.inr (Or.inr h))
    · intro X hX
      rw [AR.toRT_run] at hX
      have hX' := bags_chain_zero hB1 X hX
      rw [AR.toRT_run]
      exact hCB X (by
        rcases hX' with h | ⟨J, hJ, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, J, hJ, h⟩)
        · exact Or.inr (Or.inr h))

end Lax689794Proofs.Chars

end

end SourceModule34

-- Lax689794Proofs.Chars.MergeFinal
section SourceModule35

/-! ### `Lax689794Proofs.Chars.MergeCanon` -/

section

/-!
# The merged run is canonical, and its shape (C3)

`merge_canon`: the merged analysis `M` of `mergeAR A A' c = some M` is canonical (so `analyze B M.toRT = M`), has the
label of `A`, and the same vertices in its label tree.  Along the way: path bounds, `mergeChain` facts, `F4` lemmas.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## lattice paths -/

theorem path_bounds : ∀ (P : List (ℕ × ℕ)), P.IsChain LStep → ∀ x, P.getLast? = some x →
    ∀ p ∈ P, p.1 ≤ x.1 ∧ p.2 ≤ x.2 := by
  intro P
  induction P with
  | nil => intro _ x hx; simp at hx
  | cons p0 rest ih =>
    intro hc x hx p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact chain_le_last rest p hc x (by rw [hx]; rfl)
    · cases rest with
      | nil => simp at hp
      | cons q rest' =>
        rw [List.isChain_cons_cons] at hc
        rw [List.getLast?_cons_cons] at hx
        exact ih hc.2 x hx p hp

theorem path_zero {P : List (ℕ × ℕ)} (h : PathTo 0 0 P) : P = [(0, 0)] := by
  rcases h.split with ⟨_, _, hP⟩ | ⟨P', p, hP, hp, hst⟩
  · exact hP
  · exfalso
    unfold LStep at hst
    simp only at hst
    omega

/-! ## `mergeChain` -/

theorem mergeChain_length (na nb : List CNode) : ∀ (Q : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (mergeChain na nb prev Q).length = Q.length := by
  intro Q
  induction Q with
  | nil => intro prev; rfl
  | cons q rest ih =>
    intro prev
    obtain ⟨i, j⟩ := q
    rw [mergeChain_cons]
    simp [ih]

theorem mem_mergeChain (na nb : List CNode) : ∀ (Q : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)) (n : CNode),
    n ∈ mergeChain na nb prev Q → ∃ i j, (i, j) ∈ Q ∧ n.bag = cbag na i ∪ cbag nb j ∧
      ∀ J ∈ n.junk, J ∈ cjunk na i ∨ J ∈ cjunk nb j := by
  intro Q
  induction Q with
  | nil => intro prev n h; simp [mergeChain] at h
  | cons q rest ih =>
    intro prev n h
    obtain ⟨i, j⟩ := q
    rw [mergeChain_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨i, j, List.mem_cons_self, rfl, ?_⟩
      intro J hJ
      simp only [List.mem_append] at hJ
      rcases hJ with hJ | hJ
      · left; cases hb : nw1 prev i <;> simp [hb] at hJ; exact hJ
      · right; cases hb : nw2 prev j <;> simp [hb] at hJ; exact hJ
    · obtain ⟨i', j', hmem, h1, h2⟩ := ih _ n h
      exact ⟨i', j', List.mem_cons_of_mem _ hmem, h1, h2⟩

/-! ## aligned lists (four) -/

theorem F4.mem_right {α β γ δ : Type} {P : α → β → γ → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      ∀ d ∈ ds, ∃ a ∈ as, ∃ b ∈ bs, ∃ c ∈ cs, P a b c d
  | [], [], [], [], _, d, hd => by simp at hd
  | a0 :: as, b0 :: bs, c0 :: cs, d0 :: ds, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨a0, by simp, b0, by simp, c0, by simp, h.1⟩
    · obtain ⟨a, ha, b, hb, c, hc, hP⟩ := F4.mem_right h.2 d hd
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hP⟩
  | [], [], [], _ :: _, h, _, _ => absurd h (by simp [F4])
  | [], [], _ :: _, _, h, _, _ => absurd h (by simp [F4])
  | [], _ :: _, _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F4])

theorem F4.mem_left {α β γ δ : Type} {P : α → β → γ → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      ∀ a ∈ as, ∃ b ∈ bs, ∃ c ∈ cs, ∃ d ∈ ds, P a b c d
  | [], [], [], [], _, a, ha => by simp at ha
  | a0 :: as, b0 :: bs, c0 :: cs, d0 :: ds, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b0, by simp, c0, by simp, d0, by simp, h.1⟩
    · obtain ⟨b, hb, c, hc, d, hd, hP⟩ := F4.mem_left h.2 a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, hP⟩
  | [], [], [], _ :: _, h, _, _ => absurd h (by simp [F4])
  | [], [], _ :: _, _, h, _, _ => absurd h (by simp [F4])
  | [], _ :: _, _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h, _, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => absurd h (by simp [F4])

theorem F4.pairwise {α β γ δ : Type} {P : α → β → γ → δ → Prop} {RA : α → α → Prop} {RD : δ → δ → Prop}
    (hstep : ∀ a1 b1 c1 d1 a2 b2 c2 d2, P a1 b1 c1 d1 → P a2 b2 c2 d2 → RA a1 a2 → RD d1 d2) :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, F4 P as bs cs ds →
      as.Pairwise RA → ds.Pairwise RD
  | [], [], [], [], _, _ => List.Pairwise.nil
  | a0 :: as, b0 :: bs, c0 :: cs, d0 :: ds, h, hA => by
    rw [List.pairwise_cons] at hA ⊢
    refine ⟨fun d hd => ?_, F4.pairwise hstep h.2 hA.2⟩
    obtain ⟨a, ha, b, hb, c, hc, hP⟩ := F4.mem_right h.2 d hd
    exact hstep _ _ _ _ _ _ _ _ h.1 hP (hA.1 a ha)
  | [], [], [], _ :: _, h, _ => absurd h (by simp [F4])
  | [], [], _ :: _, _, h, _ => absurd h (by simp [F4])
  | [], _ :: _, _, _, h, _ => absurd h (by simp [F4])
  | _ :: _, [], _, _, h, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h, _ => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h, _ => absurd h (by simp [F4])

/-! ## `mergeAR` preserves the shape -/

theorem merge_canon {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) (kmax : ℕ) :
    ∀ (A A' : AR) (c : CT) (M : AR), Canon B A → Canon B A' → Pkg Ua A → Pkg Ub A' →
      c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') →
      mergeAR A A' c = some M →
      Canon B M ∧ M.S = A.S ∧ M.kids.length = A.kids.length ∧
        CT.verts (AR.charF Finset.card M) = CT.verts (AR.charF Finset.card A) := by
  intro A
  induction A using AR.ind with
  | _ S nA kA ih =>
    intro A' c M hcA hcA' hpA hpA' hc hM
    obtain ⟨S', nB, kB⟩ := A'
    obtain ⟨T, ty, tk⟩ := c
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, hcd, hkk, hd⟩ := joinC_inv hc
    obtain ⟨rfl, rfl, rfl⟩ : T = S ∧ ty = d ∧ tk = kk := by
      simp only [node.injEq] at hcd; exact hcd
    subst hSS
    obtain ⟨Q, kM, hQ, hK, rfl⟩ := mergeAR_inv hM
    have hF4 := mergeKids_F4 kA kB tk kM hK
    have hF3 : F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB tk :=
      joinKids_F3 kmax (f := AR.charF Finset.card) (g := AR.charF Finset.card) kA kB tk
        (by simpa [AR.charFL_eq] using hkk)
    rw [canon_run] at hcA hcA'
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hcA
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := hcA'
    have hpA1 := (pkg_run Ua _ _ _).1 hpA
    have hpB1 := (pkg_run Ub _ _ _).1 hpA'
    -- the kids
    have hkids : F4 (fun a b t m => Canon B m ∧ m.S = a.S ∧ m.kids.length = a.kids.length ∧
        CT.verts (AR.charF Finset.card m) = CT.verts (AR.charF Finset.card a)) kA kB tk kM := by
      have key : ∀ (kA : List AR) (kB : List AR) (kk : List CT) (kM : List AR),
          (∀ a ∈ kA, ∀ (b : AR) (t : CT) (m : AR), Canon B a → Canon B b → Pkg Ua a → Pkg Ub b →
            t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b) → mergeAR a b t = some m →
            Canon B m ∧ m.S = a.S ∧ m.kids.length = a.kids.length ∧
              CT.verts (AR.charF Finset.card m) = CT.verts (AR.charF Finset.card a)) →
          (∀ a ∈ kA, Canon B a ∧ Pkg Ua a) → (∀ b ∈ kB, Canon B b ∧ Pkg Ub b) →
          F4 (fun a b t m => mergeAR a b t = some m) kA kB kk kM →
          F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB kk →
          F4 (fun a b t m => Canon B m ∧ m.S = a.S ∧ m.kids.length = a.kids.length ∧
            CT.verts (AR.charF Finset.card m) = CT.verts (AR.charF Finset.card a)) kA kB kk kM := by
        intro kA
        induction kA with
        | nil =>
          intro kB kk kM _ _ _ h4 h3
          cases kB <;> cases kk <;> cases kM <;> simp_all [F4, F3]
        | cons a kA ih' =>
          intro kB kk kM hih hca hcb h4 h3
          cases kB with
          | nil => cases kk <;> cases kM <;> simp [F4] at h4
          | cons b kB =>
            cases kk with
            | nil => simp [F4] at h4
            | cons t kk =>
              cases kM with
              | nil => simp [F4] at h4
              | cons m kM =>
                refine ⟨hih a (by simp) b t m (hca a (by simp)).1 (hcb b (by simp)).1 (hca a (by simp)).2
                  (hcb b (by simp)).2 h3.1 h4.1, ih' kB kk kM (fun a' ha' => hih a' (List.mem_cons_of_mem _ ha'))
                  (fun a' ha' => hca a' (List.mem_cons_of_mem _ ha'))
                  (fun b' hb' => hcb b' (List.mem_cons_of_mem _ hb')) h4.2 h3.2⟩
      exact key kA kB tk kM (fun a ha b t m hca hcb hpa hpb ht hm => ih a ha b t m hca hcb hpa hpb ht hm)
        (fun a ha => ⟨hA7 a ha, hpA1.2.2 a ha⟩) (fun b hb => ⟨hB7 b hb, hpB1.2.2 b hb⟩) hF4 hF3
    have hlens := hF4.length_eq
    -- bounds of the path
    obtain ⟨hpath1, hpath2, hpath3⟩ := (findPath_spec hQ).1
    have hlenA : (nA.map (fun n => n.bag.card)).length = nA.length := List.length_map _
    have hlenB : (nB.map (fun n => n.bag.card)).length = nB.length := List.length_map _
    have hbnd := path_bounds Q hpath3 _ hpath2
    have hnA : 0 < nA.length := List.length_pos_iff.2 hA1
    have hnB : 0 < nB.length := List.length_pos_iff.2 hB1
    have hQne : Q ≠ [] := by rintro rfl; simp at hpath1
    refine ⟨?_, rfl, hlens.2.2.symm, ?_⟩
    · rw [canon_run]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have := mergeChain_length nA nB Q none
        rw [h] at this
        exact hQne (List.length_eq_zero_iff.1 this.symm)
      · intro n hn
        obtain ⟨i, j, hij, hb, hj⟩ := mem_mergeChain nA nB Q none n hn
        have hb1 := hbnd (i, j) hij
        have hi : i < nA.length := by simp only [hlenA, hlenB] at hb1; omega
        have hj' : j < nB.length := by simp only [hlenA, hlenB] at hb1; omega
        have hmA : nA[i] ∈ nA := List.getElem_mem hi
        have hmB : nB[j] ∈ nB := List.getElem_mem hj'
        refine ⟨?_, ?_⟩
        · rw [hb, Finset.union_inter_distrib_right, cbag_mem hi, cbag_mem hj', (hA2 _ hmA).1, (hB2 _ hmB).1,
            Finset.union_self]
        · intro J hJ
          rcases hj J hJ with h | h
          · rw [cjunk_mem hi] at h; exact (hA2 _ hmA).2 J h
          · rw [cjunk_mem hj'] at h; exact (hB2 _ hmB).2 J h
      · intro m hm
        obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids m hm
        have := hA3 a ha
        unfold prunedB at this ⊢
        have hl := hP.2.2.1
        have hleaf : m.isLeaf = a.isLeaf := by
          unfold AR.isLeaf
          cases hm' : m.kids <;> cases ha' : a.kids <;> simp [hm', ha'] at hl ⊢
        rw [hleaf, hP.2.1]
        exact this
      · intro m hm
        have hkA : kA.length = 1 := by rw [hlens.2.2, hm]; rfl
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hkA
        obtain ⟨a', ha', b', hb', t', ht', hP⟩ := F4.mem_right hkids m (by rw [hm]; simp)
        simp only [List.mem_singleton] at ha'
        subst ha'
        rw [hP.2.1]
        exact hA4 a' rfl
      · exact F4.pairwise (RA := fun a1 a2 => CT.key T a1.char ≤ CT.key T a2.char)
          (RD := fun d1 d2 => CT.key T d1.char ≤ CT.key T d2.char)
          (by
            intro a1 b1 c1 d1 a2 b2 c2 d2 P1 P2 h
            have e1 : CT.key T d1.char = CT.key T a1.char := by
              unfold CT.key; rw [AR.char_eq_charF, AR.char_eq_charF, P1.2.2.2]
            have e2 : CT.key T d2.char = CT.key T a2.char := by
              unfold CT.key; rw [AR.char_eq_charF, AR.char_eq_charF, P2.2.2.2]
            rw [e1, e2]; exact h) hkids hA5
      · intro hkM
        have hkA : kA = [] := by
          have : kA.length = 0 := by rw [hlens.2.2, hkM]; rfl
          exact List.length_eq_zero_iff.1 this
        have hkB : kB = [] := by
          have : kB.length = 0 := by rw [← hlens.1, hkA]; rfl
          exact List.length_eq_zero_iff.1 this
        have h1 := hA6 hkA
        have h2 := hB6 hkB
        have hQ0 : PathTo 0 0 Q := by
          refine ⟨hpath1, ?_, hpath3⟩
          rw [hpath2]; simp only [hlenA, hlenB, h1, h2]
        rw [path_zero hQ0]
        rfl
      · intro k hk
        obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids k hk
        exact hP.1
    · ext x
      simp only [AR.charF_run, CT.mem_verts, List.mem_map]
      constructor
      · rintro (h | ⟨_, ⟨k, hk, rfl⟩, hx⟩)
        · exact Or.inl h
        · obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids k hk
          exact Or.inr ⟨_, ⟨a, ha, rfl⟩, by rw [← hP.2.2.2]; exact hx⟩
      · rintro (h | ⟨_, ⟨a, ha, rfl⟩, hx⟩)
        · exact Or.inl h
        · obtain ⟨b, hb, t, ht, m, hm, hP⟩ := F4.mem_left hkids a ha
          exact Or.inr ⟨_, ⟨m, hm, rfl⟩, by rw [hP.2.2.2]; exact hx⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeSpec` -/

section

/-!
# Sizes along the merged chain: `DomC` and the width (C3)

`merge_props`: for `mergeAR A A' c = some M`, the characteristic of `M` is dominated by the join option `c`, and if all
bags of the two analysed trees have at most `kmax` elements, so do all bags of `M.toRT`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## bags of a chain -/

theorem bags_chainToRT_mem (K : List RT) : ∀ (n : List CNode), n ≠ [] → ∀ X, X ∈ (AR.chainToRT n K).bags →
    (∃ y ∈ n, X = y.bag) ∨ (∃ y ∈ n, ∃ J ∈ y.junk, X ∈ J.bags) ∨ ∃ K' ∈ K, X ∈ K'.bags := by
  intro n
  induction n with
  | nil => intro h; exact absurd rfl h
  | cons a r ih =>
    intro _ X hX
    cases r with
    | nil =>
      rw [AR.chainToRT, RT.bags_node] at hX
      rcases hX with rfl | ⟨k, hk, hX⟩
      · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, k, hk, hX⟩)
        · exact Or.inr (Or.inr ⟨k, hk, hX⟩)
    | cons b r =>
      rw [AR.chainToRT, RT.bags_node] at hX
      rcases hX with rfl | ⟨k, hk, hX⟩
      · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, k, hk, hX⟩)
        · rw [List.mem_singleton] at hk
          subst hk
          rcases ih (by simp) X hX with ⟨y, hy, hXy⟩ | ⟨y, hy, J, hJ, hXJ⟩ | h
          · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hXy⟩
          · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, J, hJ, hXJ⟩)
          · exact Or.inr (Or.inr h)

theorem bags_chainToRT_sub (K : List RT) : ∀ (n : List CNode) X,
    ((∃ J ∈ (n.map (fun y => y.junk)).flatten, X ∈ J.bags) ∨ (∃ K' ∈ K, X ∈ K'.bags) ∨ (∃ y ∈ n, X = y.bag)) →
    X ∈ (AR.chainToRT n K).bags := by
  intro n
  induction n with
  | nil =>
    intro X h
    rcases h with ⟨J, hJ, _⟩ | ⟨K', hK', hX⟩ | ⟨y, hy, _⟩
    · simp at hJ
    · rw [AR.chainToRT, RT.bags_node]; exact Or.inr ⟨K', hK', hX⟩
    · simp at hy
  | cons a r ih =>
    intro X h
    cases r with
    | nil =>
      rw [AR.chainToRT, RT.bags_node]
      rcases h with ⟨J, hJ, hX⟩ | ⟨K', hK', hX⟩ | ⟨y, hy, hXy⟩
      · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hJ
        exact Or.inr ⟨J, List.mem_append_left _ hJ, hX⟩
      · exact Or.inr ⟨K', List.mem_append_right _ hK', hX⟩
      · simp only [List.mem_singleton] at hy; subst hy; exact Or.inl hXy
    | cons b r =>
      rw [AR.chainToRT, RT.bags_node]
      rcases h with ⟨J, hJ, hX⟩ | ⟨K', hK', hX⟩ | ⟨y, hy, hXy⟩
      · rw [List.map_cons, List.flatten_cons, List.mem_append] at hJ
        rcases hJ with hJ | hJ
        · exact Or.inr ⟨J, List.mem_append_left _ hJ, hX⟩
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ih X (Or.inl ⟨J, hJ, hX⟩)⟩
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ih X (Or.inr (Or.inl ⟨K', hK', hX⟩))⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl hXy
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ih X (Or.inr (Or.inr ⟨y, hy, hXy⟩))⟩

/-! ## sizes -/

theorem exists_typical_ge (a : List ℕ) {z : ℕ} (hz : z ∈ a) : ∃ w ∈ typical a, z ≤ w := by
  have hne : a ≠ [] := List.ne_nil_of_mem hz
  refine ⟨maxOf (typical a), maxOf_mem (typical_ne_nil hne), ?_⟩
  rw [maxOf_typical]; exact le_maxOf hz

theorem mergeChain_sizes (na nb : List CNode) : ∀ (Q : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (mergeChain na nb prev Q).map (fun n => n.bag.card) =
      Q.map (fun p => (cbag na p.1 ∪ cbag nb p.2).card) := by
  intro Q
  induction Q with
  | nil => intro prev; rfl
  | cons q rest ih =>
    intro prev
    obtain ⟨i, j⟩ := q
    rw [mergeChain_cons]
    simp [ih]

theorem getD_map_card {n : List CNode} {i : ℕ} (hi : i < n.length) :
    (n.map (fun x => x.bag.card)).getD i 0 = (cbag n i).card := by
  rw [cbag_mem hi]
  simp [List.getD_eq_getElem?_getD, hi]

theorem F4_domCL {Q : AR → Prop} : ∀ {as : List AR} {bs : List AR} {cs : List CT} {ds : List AR},
    F4 (fun (_ : AR) (_ : AR) t m => DomC (AR.charF Finset.card m) t ∧ Q m) as bs cs ds →
    DomCL (ds.map (AR.charF Finset.card)) cs
  | [], [], [], [], _ => trivial
  | a :: as, b :: bs, c :: cs, d :: ds, h => ⟨h.1.1, F4_domCL h.2⟩
  | [], [], [], _ :: _, h => absurd h (by simp [F4])
  | [], [], _ :: _, _, h => absurd h (by simp [F4])
  | [], _ :: _, _, _, h => absurd h (by simp [F4])
  | _ :: _, [], _, _, h => absurd h (by simp [F4])
  | _ :: _, _ :: _, [], _, h => absurd h (by simp [F4])
  | _ :: _, _ :: _, _ :: _, [], h => absurd h (by simp [F4])

/-- **Dominance and width of the merged run.** -/
theorem merge_props {B Ua Ub : Finset ℕ} (hU : Ua ∩ Ub = B) (kmax : ℕ) :
    ∀ (A A' : AR) (c : CT) (M : AR), Canon B A → Canon B A' → Pkg Ua A → Pkg Ub A' →
      (∀ X ∈ (AR.toRT A).bags, X.card ≤ kmax) → (∀ X ∈ (AR.toRT A').bags, X.card ≤ kmax) →
      c ∈ joinC kmax (AR.charF Finset.card A) (AR.charF Finset.card A') →
      mergeAR A A' c = some M →
      DomC (AR.charF Finset.card M) c ∧ ∀ Y ∈ (AR.toRT M).bags, Y.card ≤ kmax := by
  intro A
  induction A using AR.ind with
  | _ S nA kA ih =>
    intro A' c M hcA hcA' hpA hpA' hWA hWB hc hM
    obtain ⟨S', nB, kB⟩ := A'
    obtain ⟨T, ty, tk⟩ := c
    rw [AR.charF_run, AR.charF_run] at hc
    obtain ⟨hSS, hlen, d, kk, hcd, hkk, hd⟩ := joinC_inv hc
    obtain ⟨rfl, rfl, rfl⟩ : T = S ∧ ty = d ∧ tk = kk := by
      simp only [node.injEq] at hcd; exact hcd
    subst hSS
    obtain ⟨Q, kM, hQ, hK, rfl⟩ := mergeAR_inv hM
    have hF4 := mergeKids_F4 kA kB tk kM hK
    have hF3 : F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB tk :=
      joinKids_F3 kmax (f := AR.charF Finset.card) (g := AR.charF Finset.card) kA kB tk
        (by simpa [AR.charFL_eq] using hkk)
    rw [canon_run] at hcA hcA'
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := hcA
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := hcA'
    have hpA1 := (pkg_run Ua _ _ _).1 hpA
    have hpB1 := (pkg_run Ub _ _ _).1 hpA'
    have hlens := hF4.length_eq
    -- kids
    have hkids : F4 (fun a b t m => DomC (AR.charF Finset.card m) t ∧ ∀ Y ∈ (AR.toRT m).bags, Y.card ≤ kmax)
        kA kB tk kM := by
      have key : ∀ (kA : List AR) (kB : List AR) (kk : List CT) (kM : List AR),
          (∀ a ∈ kA, ∀ (b : AR) (t : CT) (m : AR), Canon B a → Canon B b → Pkg Ua a → Pkg Ub b →
            (∀ X ∈ (AR.toRT a).bags, X.card ≤ kmax) → (∀ X ∈ (AR.toRT b).bags, X.card ≤ kmax) →
            t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b) → mergeAR a b t = some m →
            DomC (AR.charF Finset.card m) t ∧ ∀ Y ∈ (AR.toRT m).bags, Y.card ≤ kmax) →
          (∀ a ∈ kA, Canon B a ∧ Pkg Ua a ∧ ∀ X ∈ (AR.toRT a).bags, X.card ≤ kmax) →
          (∀ b ∈ kB, Canon B b ∧ Pkg Ub b ∧ ∀ X ∈ (AR.toRT b).bags, X.card ≤ kmax) →
          F4 (fun a b t m => mergeAR a b t = some m) kA kB kk kM →
          F3 (fun a b t => t ∈ joinC kmax (AR.charF Finset.card a) (AR.charF Finset.card b)) kA kB kk →
          F4 (fun a b t m => DomC (AR.charF Finset.card m) t ∧ ∀ Y ∈ (AR.toRT m).bags, Y.card ≤ kmax)
            kA kB kk kM := by
        intro kA
        induction kA with
        | nil =>
          intro kB kk kM _ _ _ h4 h3
          cases kB <;> cases kk <;> cases kM <;> simp_all [F4, F3]
        | cons a kA ih' =>
          intro kB kk kM hih hca hcb h4 h3
          cases kB with
          | nil => cases kk <;> cases kM <;> simp [F4] at h4
          | cons b kB =>
            cases kk with
            | nil => simp [F4] at h4
            | cons t kk =>
              cases kM with
              | nil => simp [F4] at h4
              | cons m kM =>
                have hca' := hca a (by simp)
                have hcb' := hcb b (by simp)
                refine ⟨hih a (by simp) b t m hca'.1 hcb'.1 hca'.2.1 hcb'.2.1 hca'.2.2 hcb'.2.2 h3.1 h4.1,
                  ih' kB kk kM (fun a' ha' => hih a' (List.mem_cons_of_mem _ ha'))
                  (fun a' ha' => hca a' (List.mem_cons_of_mem _ ha'))
                  (fun b' hb' => hcb b' (List.mem_cons_of_mem _ hb')) h4.2 h3.2⟩
      -- bags of the kids are bags of the parent
      have hbagsA : ∀ a ∈ kA, ∀ X ∈ (AR.toRT a).bags, X.card ≤ kmax := by
        intro a ha X hX
        apply hWA
        rw [AR.toRT_run]
        exact bags_chainToRT_sub _ nA X (Or.inr (Or.inl ⟨AR.toRT a, List.mem_map.2 ⟨a, ha, rfl⟩, hX⟩))
      have hbagsB : ∀ b ∈ kB, ∀ X ∈ (AR.toRT b).bags, X.card ≤ kmax := by
        intro b hb X hX
        apply hWB
        rw [AR.toRT_run]
        exact bags_chainToRT_sub _ nB X (Or.inr (Or.inl ⟨AR.toRT b, List.mem_map.2 ⟨b, hb, rfl⟩, hX⟩))
      exact key kA kB tk kM (fun a ha b t m hca hcb hpa hpb hwa hwb ht hm => ih a ha b t m hca hcb hpa hpb hwa hwb ht hm)
        (fun a ha => ⟨hA7 a ha, hpA1.2.2 a ha, hbagsA a ha⟩) (fun b hb => ⟨hB7 b hb, hpB1.2.2 b hb, hbagsB b hb⟩)
        hF4 hF3
    -- path data
    obtain ⟨hpath1, hpath2, hpath3⟩ := (findPath_spec hQ).1
    have hdom := (findPath_spec hQ).2
    have hlenA : (nA.map (fun n => n.bag.card)).length = nA.length := List.length_map _
    have hlenB : (nB.map (fun n => n.bag.card)).length = nB.length := List.length_map _
    have hbnd := path_bounds Q hpath3 _ hpath2
    have hnA : 0 < nA.length := List.length_pos_iff.2 hA1
    have hnB : 0 < nB.length := List.length_pos_iff.2 hB1
    have hfA := chainToRT_facts (kA.map AR.toRT) nA
    have hfB := chainToRT_facts (kB.map AR.toRT) nB
    rw [AR.toRT_run] at hpA1 hpB1
    -- inside the path
    have hin : ∀ p ∈ Q, p.1 < nA.length ∧ p.2 < nB.length := by
      intro p hp
      have := hbnd p hp
      simp only [hlenA, hlenB] at this
      omega
    -- the size at a path point
    have hsize : ∀ p ∈ Q, (cbag nA p.1 ∪ cbag nB p.2).card =
        (nA.map (fun n => n.bag.card)).getD p.1 0 + (nB.map (fun n => n.bag.card)).getD p.2 0 - T.card := by
      intro p hp
      obtain ⟨hi, hj⟩ := hin p hp
      have hmA : nA[p.1] ∈ nA := List.getElem_mem hi
      have hmB : nB[p.2] ∈ nB := List.getElem_mem hj
      rw [getD_map_card hi, getD_map_card hj]
      have hAB : cbag nA p.1 ∩ cbag nB p.2 = T := by
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
          rw [cbag_mem hi] at h1; rw [cbag_mem hj] at h2
          have hxB : x ∈ B := by rw [← hU]; exact Finset.mem_inter.2 ⟨(hpA1.2.1 (hfA.1 _ hmA h1)), hpB1.2.1 (hfB.1 _ hmB h2)⟩
          rw [← (hA2 _ hmA).1]; exact Finset.mem_inter.2 ⟨h1, hxB⟩
        · intro x hx
          have h1 : x ∈ nA[p.1].bag := by rw [← (hA2 _ hmA).1] at hx; exact (Finset.mem_inter.1 hx).1
          have h2 : x ∈ nB[p.2].bag := by rw [← (hB2 _ hmB).1] at hx; exact (Finset.mem_inter.1 hx).1
          rw [cbag_mem hi, cbag_mem hj]
          exact Finset.mem_inter.2 ⟨h1, h2⟩
      have := Finset.card_union_add_card_inter (cbag nA p.1) (cbag nB p.2)
      rw [hAB] at this
      omega
    have hSle : ∀ p ∈ Q, T.card ≤ (nA.map (fun n => n.bag.card)).getD p.1 0 := by
      intro p hp
      obtain ⟨hi, _⟩ := hin p hp
      have hmA : nA[p.1] ∈ nA := List.getElem_mem hi
      rw [getD_map_card hi, cbag_mem hi]
      apply Finset.card_le_card
      rw [← (hA2 _ hmA).1]; exact Finset.inter_subset_left
    have hpathSums : ∀ z ∈ pathSum (nA.map (fun n => n.bag.card)) (nB.map (fun n => n.bag.card)) Q,
        T.card ≤ z := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      have := hSle p hp
      omega
    have hsizes : (mergeChain nA nB none Q).map (fun n => n.bag.card) =
        (pathSum (nA.map (fun n => n.bag.card)) (nB.map (fun n => n.bag.card)) Q).map (· - T.card) := by
      rw [mergeChain_sizes]
      unfold pathSum
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp]
      exact hsize p hp
    constructor
    · rw [AR.charF_run]
      refine ⟨rfl, ?_, ?_⟩
      · have : (List.map (fun n => Finset.card n.bag) (mergeChain nA nB none Q)) =
            (pathSum (nA.map (fun n => n.bag.card)) (nB.map (fun n => n.bag.card)) Q).map (· - T.card) := hsizes
        rw [this, typical_map_sub _ _ hpathSums]
        exact hdom
      · exact F4_domCL hkids
    · intro Y hY
      rw [AR.toRT_run] at hY
      have hne : mergeChain nA nB none Q ≠ [] := by
        intro h
        have := mergeChain_length nA nB Q none
        rw [h] at this
        have hQne : Q ≠ [] := by rintro rfl; simp at hpath1
        exact hQne (List.length_eq_zero_iff.1 this.symm)
      rcases bags_chainToRT_mem _ _ hne Y hY with ⟨y, hy, rfl⟩ | ⟨y, hy, J, hJ, hYJ⟩ | ⟨K', hK', hYK⟩
      · -- a merged chain bag
        have hmem : y.bag.card ∈ (mergeChain nA nB none Q).map (fun n => n.bag.card) :=
          List.mem_map.2 ⟨y, hy, rfl⟩
        rw [hsizes] at hmem
        obtain ⟨z, hz, hzeq⟩ := List.mem_map.1 hmem
        obtain ⟨w, hw, hzw⟩ := exists_typical_ge _ hz
        obtain ⟨y', hy', hwy⟩ := hdom.exists_le (List.mem_map.2 ⟨w, hw, rfl⟩)
        have hall := (List.all_eq_true.1 (List.mem_filter.1 hd).2) y' hy'
        simp only [decide_eq_true_eq] at hall
        omega
      · obtain ⟨i, j, hij, hb, hj⟩ := mem_mergeChain nA nB Q none y hy
        obtain ⟨hi, hj'⟩ := hin (i, j) hij
        simp only at hi hj'
        rcases hj J hJ with h | h
        · rw [cjunk_mem hi] at h
          apply hWA
          rw [AR.toRT_run]
          exact bags_chainToRT_sub _ nA Y (Or.inl ⟨J, List.mem_flatten.2 ⟨nA[i].junk,
            List.mem_map.2 ⟨nA[i], List.getElem_mem hi, rfl⟩, h⟩, hYJ⟩)
        · rw [cjunk_mem hj'] at h
          apply hWB
          rw [AR.toRT_run]
          exact bags_chainToRT_sub _ nB Y (Or.inl ⟨J, List.mem_flatten.2 ⟨nB[j].junk,
            List.mem_map.2 ⟨nB[j], List.getElem_mem hj', rfl⟩, h⟩, hYJ⟩)
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hK'
        obtain ⟨a, ha, b, hb, t, ht, hP⟩ := F4.mem_right hkids m hm
        exact hP.2 Y hYK

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.MergeFinal` -/

section

/-!
# `mergeReal_spec`, `realJoin_spec`, `realize_join` (C3)

The realisation of a join option: two partial decompositions `ta`, `tb` of the two sides of a join node, and an option
`c` of the join of their characteristics, are merged by `mergeReal` into a partial decomposition of the join node
whose characteristic is dominated by `c`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem allne_analyze (B : Finset ℕ) (t : RT) : AR.All (fun _ c => c ≠ []) (analyze B t) :=
  AR.All.mono (fun _ c h => h.1) _ (analyze_all B t)

/-- `mergeReal`: for a join option `c` of the *actual* characteristics. -/
theorem verified_mergeReal_spec {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {c : CT}
    (hc : c ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)) :
    ∃ t, mergeReal a.bag ta tb c = some t ∧ PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by
  have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
  obtain ⟨hab, hsub, -, -, hcross⟩ := hg'
  have hBa : a.bag ⊆ a.under := NT.bag_subset_under a
  have hBb : a.bag ⊆ b.under := hab ▸ NT.bag_subset_under b
  have hUab : a.under ∩ b.under = a.bag := Finset.Subset.antisymm hsub (Finset.subset_inter hBa hBb)
  set B := a.bag with hB
  set A := analyze B ta with hA
  set A' := analyze B tb with hA'
  have hcA : Canon B A := analyze_canon B ta
  have hcA' : Canon B A' := analyze_canon B tb
  have hpA : Pkg a.under A := pkg_analyze B a.under ta ha.1.conn (by rw [ha.1.verts_eq])
  have hpA' : Pkg b.under A' := pkg_analyze B b.under tb hb.1.conn (by rw [hb.1.verts_eq])
  have hc' : c ∈ joinC (k + 1) (AR.charF Finset.card A) (AR.charF Finset.card A') := by
    rw [char_eq_charF, char_eq_charF] at hc; exact hc
  obtain ⟨M, hM⟩ := mergeAR_exists (k + 1) A A' c (allne_analyze B ta) (allne_analyze B tb) hc'
  have hWA : ∀ X ∈ (AR.toRT A).bags, X.card ≤ k + 1 := width_toRT_analyze B ha.2
  have hWB : ∀ X ∈ (AR.toRT A').bags, X.card ≤ k + 1 := width_toRT_analyze B hb.2
  obtain ⟨hdom, hwidth⟩ := merge_props hUab (k + 1) A A' c M hcA hcA' hpA hpA' hWA hWB hc' hM
  have hiface := merge_interface hUab (k + 1) A A' c M hcA hcA' hpA hpA' hc' hM
  have hcanon := (merge_canon hUab (k + 1) A A' c M hcA hcA' hpA hpA' hc' hM).1
  refine ⟨AR.toRT M, ?_, ⟨⟨?_, ?_, hiface.conn⟩, hwidth⟩, ?_⟩
  · unfold mergeReal
    rw [hM]; rfl
  · -- vertices
    rw [hiface.verts, verts_toRT_analyze, verts_toRT_analyze, ha.1.verts_eq, hb.1.verts_eq]
    rfl
  · -- edges
    intro u v huv hu hv
    have hcov : ∀ {X : Finset ℕ}, X ∈ ta.bags ∨ X ∈ tb.bags → u ∈ X → v ∈ X →
        ∃ Y ∈ (AR.toRT M).bags, u ∈ Y ∧ v ∈ Y := by
      intro X hX hu' hv'
      rcases hX with hX | hX
      · obtain ⟨Y, hY, hXY⟩ := hiface.bagsA X ((mem_bags_toRT_analyze B ta X).2 hX)
        exact ⟨Y, hY, hXY hu', hXY hv'⟩
      · obtain ⟨Y, hY, hXY⟩ := hiface.bagsB X ((mem_bags_toRT_analyze B tb X).2 hX)
        exact ⟨Y, hY, hXY hu', hXY hv'⟩
    simp only [NT.under, Finset.mem_union] at hu hv
    by_cases hua : u ∈ a.under
    · by_cases hva : v ∈ a.under
      · obtain ⟨X, hX, hxu, hxv⟩ := ha.1.edges u v huv hua hva
        exact hcov (Or.inl hX) hxu hxv
      · have hvb : v ∈ b.under := hv.resolve_left hva
        by_cases hub : u ∈ b.under
        · obtain ⟨X, hX, hxu, hxv⟩ := hb.1.edges u v huv hub hvb
          exact hcov (Or.inr hX) hxu hxv
        · exfalso
          have hadj : adj u v = true ∨ adj v u = true := by
            have h := huv
            simp only [Adj.graph, SimpleGraph.fromRel_adj] at h
            exact h.2
          rcases hcross u hua v hvb hadj with h | h
          · exact hub (hBb h)
          · exact hva (hBa h)
    · have hub : u ∈ b.under := hu.resolve_left hua
      by_cases hvb : v ∈ b.under
      · obtain ⟨X, hX, hxu, hxv⟩ := hb.1.edges u v huv hub hvb
        exact hcov (Or.inr hX) hxu hxv
      · have hva : v ∈ a.under := hv.resolve_right hvb
        exfalso
        have hadj : adj v u = true ∨ adj u v = true := by
          have h := huv.symm
          simp only [Adj.graph, SimpleGraph.fromRel_adj] at h
          exact h.2
        rcases hcross v hva u hub hadj with h | h
        · exact hvb (hBb h)
        · exact hua (hBa h)
  · -- the characteristic
    rw [char_eq_charF, analyze_toRT B M hcanon]
    exact hdom

end Lax689794Proofs.Chars

end

end SourceModule35


theorem solution : type_of% @Lax689794Proofs.Chars.verified_mergeReal_spec := @Lax689794Proofs.Chars.verified_mergeReal_spec

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
