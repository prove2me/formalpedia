-- Prove2me | solution 1 for Lax689794Proofs.Fun.E6b.extractFirst_runs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:16:04.986737+00:00
-- url     : https://prove2.me/submissions/a2115b14-61fc-4059-81a6-0b00abdd867b

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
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
import Theorems.hex_3e.hex_09.Thm_Lax689794Proofs_Chars_applyPlan_spec
import Theorems.hex_ec.hex_9a.Thm_Lax689794Proofs_Chars_ir_aux
import Theorems.hex_9e.hex_9b.Thm_Lax689794Proofs_Chars_length_le_of_nodup
import Theorems.hex_ab.hex_31.Thm_Lax689794Proofs_Chars_mergeReal_spec
import Theorems.hex_89.hex_07.Thm_Lax689794Proofs_Fun_E2_joinC_runs_e12
import Theorems.hex_a7.hex_f3.Thm_Lax689794Proofs_Fun_E2_norm_runs
import Theorems.hex_40.hex_76.Thm_Lax689794Proofs_Fun_E4_introCb_runs
import Theorems.hex_d3.hex_7c.Thm_Lax689794Proofs_Fun_E6b_realIntro_at
import Theorems.hex_22.hex_8e.Thm_Lax689794Proofs_Fun_E6b_realJoin_at
import Theorems.hex_0a.hex_98.Thm_Lax689794Proofs_Seq_nf_length_le

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Trees.Basic
section SourceModule0

/-!
# Decompositions as inductive rooted trees, nice trees (definitions; the two bridges live in `Trees/Bridge1`, `Trees/Bridge2`)

**Representation decision (PLAN §a).**  All the algorithmic mathematics lives on *inductive rooted trees with
`Finset ℕ` bags* (`RT`), and on *nice trees* (`NT`).  Validity is a recursive predicate (no `SimpleGraph` tree
structure, no node types).  There are exactly two bridges, both proved once and used only at the two ends:

* `RT ↔ Lax228581.Treewidth.TreeDecomposition`   (`hasTreewidthAtMost_iff_rt`)  — the *statement* of the
  concept (`¬ HasTreewidthAtMost` for the negative answer);
* `NT ↔ GraphWords.NiceDecomposition`            (`niceDecomposition_encode`, `niceDecomposition_parse`) — the
  *word format* of input and output.

Every vertex is a natural number; a graph on `Fin n` is lifted along `Fin.val`.
-/

namespace Lax689794Proofs.Trees

open Lax228581.Treewidth

/-! ## rooted decomposition trees -/

namespace RT

mutual
/-- Number of nodes. -/
def size : RT → ℕ
  | node _ ks => 1 + sizeL ks
def sizeL : List RT → ℕ
  | [] => 0
  | k :: ks => size k + sizeL ks
end

end RT

/-! ## nice trees -/

/-! ### The word format (`GraphWords`) -/

end Lax689794Proofs.Trees

end SourceModule0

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

theorem InR.symm {z x y : ℕ} (h : InR z x y) : InR z y x := by unfold InR at *; omega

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

theorem Reach.append_right (c : List ℕ) {a b : List ℕ} (h : Reach a b) : Reach (a ++ c) (b ++ c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact ih.tail (hr.append_right c)

theorem NF.append_left {a b : List ℕ} (h : NF (a ++ b)) : NF a := fun _ hc =>
  h _ (hc.append_right b)

theorem NF.append_right {a b : List ℕ} (h : NF (a ++ b)) : NF b := fun _ hc =>
  h _ (hc.append_left a)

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

@[simp] theorem typical_nil : typical [] = [] := rfl

theorem typical_of_nf {a : List ℕ} (h : NF a) : typical a = a := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a y ih =>
    rw [typical_concat, ih h.append_left]
    exact push_of_nf h

theorem typical_typical (a : List ℕ) : typical (typical a) = typical a :=
  typical_of_nf (nf_typical a)

theorem typical_ne_nil {a : List ℕ} (h : a ≠ []) : typical a ≠ [] := by
  induction a using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton b y _ => rw [typical_concat]; exact push_ne_nil _ _

theorem typical_singleton (x : ℕ) : typical [x] = [x] := by
  have := typical_concat [] x
  rw [List.nil_append, typical_nil, push_nil] at this
  exact this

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

/-- `a` is a typical sequence: `a = τ a`. -/
def IsTypical (a : List ℕ) : Prop := typical a = a

theorem isTypical_iff_nf {a : List ℕ} : IsTypical a ↔ NF a :=
  ⟨fun h => h ▸ nf_typical a, typical_of_nf⟩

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

/-- `count ≤ M(b)` for a characteristic on `b` boundary vertices: at most `b` non-root leaf runs (each owns a
vertex), at most `b` branching runs, and at most `2b + 1` runs on a path of single-kid runs (each vertex enters and
leaves once): `count ≤ (2b + 2)(2b + 2)`. -/
def runBound (b : ℕ) : ℕ := (2 * b + 2) * (2 * b + 2)

end CT

end Lax689794Proofs.Chars

/-! ## the characteristic of a real rooted decomposition -/

end SourceModule7

-- Lax689794Proofs.Chars.Alg
section SourceModule8

/-! ## graphs, partial decompositions -/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## phase A: the tables -/

/-! ## phase B: analysis of a real tree -/

/-! ## phase B: surgery on the analysis -/

/-! ## phase B: merging two real trees along lattice paths (join) -/

/-! ## phase B: extraction -/

/-! ## Kloks: from a rooted decomposition to a nice one -/

/-! ## T1 and T2 -/

/-! ## counting (BP6) -/

/-- The bound on the number of characteristics. -/
def charBound (b kmax : ℕ) : ℕ := 2 ^ (16 * (b + 1) ^ 2 * (b + kmax + 2))

end Lax689794Proofs.Chars

end SourceModule8

-- Lax689794Proofs.Seq.Concat
section SourceModule9

/-!
# Concatenation and splits (Lemmas 3.17–3.20, Def. 3.10)

Concatenation `∘ab` of the paper is `a ++ b`.
-/

namespace Lax689794Proofs.Seq

theorem typical_append_typical_left (a b : List ℕ) :
    typical (a ++ b) = typical (typical a ++ b) :=
  typical_reach ((reach_typical a).append_right b)

theorem typical_append_typical_right (a b : List ℕ) :
    typical (a ++ b) = typical (a ++ typical b) :=
  typical_reach ((reach_typical b).append_left a)

/-- **Lemma 3.19**: `a' ≺ a` and `b' ≺ b` ⟹ `∘a'b' ≺ ∘ab`. -/
theorem Dom.append {a b a' b' : List ℕ} (h1 : Dom a' a) (h2 : Dom b' b) :
    Dom (a' ++ b') (a ++ b) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h1
  obtain ⟨u, v, hu, hv, huv⟩ := h2
  exact ⟨x ++ u, y ++ v, hx.append hu, hy.append hv, hxy.append huv⟩

/-! ### Splits (Def. 3.10) -/

/-- A split of the first type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_f..a_n)` (`1 ≤ f ≤ n`). -/
def Split1 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f ≤ a.length ∧ d1 = a.take f ∧ d2 = a.drop (f - 1)

/-- A split of the second type: `δ₁ = (a₁..a_f)`, `δ₂ = (a_{f+1}..a_n)` (`1 ≤ f < n`, so that
`δ₂` is a sequence). -/
def Split2 (a d1 d2 : List ℕ) : Prop :=
  ∃ f, 1 ≤ f ∧ f < a.length ∧ d1 = a.take f ∧ d2 = a.drop f

theorem mem_splits1 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits1 a ↔ Split1 a d1 d2 := by
  unfold splits1 Split1
  simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits2 {a d1 d2 : List ℕ} : (d1, d2) ∈ splits2 a ↔ Split2 a d1 d2 := by
  unfold splits2 Split2
  simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨f, h1, h2, rfl, rfl⟩
  · rintro ⟨f, h1, h2, rfl, rfl⟩; exact ⟨f, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_splits {a d1 d2 : List ℕ} :
    (d1, d2) ∈ splits a ↔ Split1 a d1 d2 ∨ Split2 a d1 d2 := by
  unfold splits; rw [Finset.mem_union, mem_splits1, mem_splits2]

/-! ### Lemma 3.20 -/

/-- Cutting an extension after the block of the first `f` entries. -/
theorem ext_cut : ∀ {t a : List ℕ} (f : ℕ), Ext t a →
    ∃ a1 a2, a = a1 ++ a2 ∧ Ext (t.take f) a1 ∧ Ext (t.drop f) a2 := by
  intro t
  induction t with
  | nil =>
    intro a f h
    rw [ext_nil_iff] at h; subst h
    exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x t ih =>
    intro a f h
    cases f with
    | zero => exact ⟨[], a, rfl, by simp, by simpa using h⟩
    | succ f =>
      obtain ⟨p, a0, rfl, ha0⟩ := ext_cons_iff.mp h
      obtain ⟨a1, a2, rfl, h1, h2⟩ := ih f ha0
      refine ⟨List.replicate (p + 1) x ++ a1, a2, by simp, ?_, by simpa using h2⟩
      rw [List.take_succ_cons]
      exact ext_cons_iff.mpr ⟨p, a1, rfl, h1⟩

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

theorem Red.reverse {a b : List ℕ} (h : Red a b) : Red a.reverse b.reverse := by
  cases h with
  | dup l x r =>
    simpa [List.reverse_append] using Red.dup r.reverse x l.reverse
  | typ l x m y r hm hz =>
    have := Red.typ r.reverse y m.reverse x l.reverse (by simpa using hm)
      (fun z hz' => (hz z (by simpa using hz')).symm)
    simpa [List.reverse_append] using this

theorem nf_reverse {a : List ℕ} (h : NF a) : NF a.reverse := by
  intro b hb
  have := hb.reverse
  rw [List.reverse_reverse] at this
  exact h _ this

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

/-- The minimum entry (`0` for the empty list). -/
def minOf : List ℕ → ℕ
  | [] => 0
  | x :: a => a.foldr min x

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

theorem foldr_min_le (x : ℕ) (a : List ℕ) : ∀ z ∈ x :: a, a.foldr min x ≤ z := by
  induction a with
  | nil => intro z hz; simp at hz; simp [hz]
  | cons y t ih =>
    intro z hz
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (min_le_right _ _).trans (ih z (by simp))
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih z (List.mem_cons_of_mem _ hz))

theorem foldr_min_mem (x : ℕ) (a : List ℕ) : a.foldr min x ∈ x :: a := by
  induction a with
  | nil => simp
  | cons y t ih =>
    simp only [List.foldr_cons]
    rcases min_choice y (t.foldr min x) with e | e
    · rw [e]; simp
    · rw [e]
      rcases List.mem_cons.1 ih with h | h
      · rw [h]; simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem minOf_le {a : List ℕ} {x : ℕ} (h : x ∈ a) : minOf a ≤ x := by
  cases a with
  | nil => simp at h
  | cons y t => exact foldr_min_le y t x h

theorem minOf_mem {a : List ℕ} (h : a ≠ []) : minOf a ∈ a := by
  cases a with
  | nil => exact absurd rfl h
  | cons y t => exact foldr_min_mem y t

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

/-! ### Windows and repetitions at the level of lists -/

theorem nf_no_win {l m r : List ℕ} {x y : ℕ} (h : NF (l ++ x :: (m ++ y :: r))) (hm : m ≠ [])
    (hz : ∀ z ∈ m, InR z x y) : False := h _ (Red.typ l x m y r hm hz)

theorem nf_no_dup {l r : List ℕ} {x : ℕ} (h : NF (l ++ x :: x :: r)) : False :=
  h _ (Red.dup l x r)

/-! ### The spiral lemma -/

/-- If `w` is strictly above all of `v ++ [e]`, then `e` is strictly below all of `v`. -/
theorem spiral_last_min {v : List ℕ} {e w : ℕ} (h : NF (v ++ [e] ++ [w]))
    (hw : ∀ x ∈ v ++ [e], x < w) : ∀ x ∈ v, e < x := by
  intro x hx
  by_contra hxe
  have hxe : x ≤ e := by omega
  have hv : v ≠ [] := List.ne_nil_of_mem hx
  obtain ⟨m0, hm0, hle⟩ : ∃ m0 ∈ v, ∀ z ∈ v, m0 ≤ z :=
    ⟨minOf v, minOf_mem hv, fun z hz => minOf_le hz⟩
  have hm0e : m0 ≤ e := (hle x hx).trans hxe
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm0
  refine nf_no_win (l := s) (m := t ++ [e]) (r := []) (x := m0) (y := w) ?_ (by simp) ?_
  · have : s ++ m0 :: t ++ [e] ++ [w] = s ++ m0 :: ((t ++ [e]) ++ w :: []) := by simp
    rwa [this] at h
  · intro z hz
    have hzw : z < w := hw z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    have hz0 : m0 ≤ z := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl
      · exact hle z (by simp [hz])
      · exact hm0e
    unfold InR; omega

/-- If `w` is strictly below all of `v ++ [e]`, then `e` is strictly above all of `v`. -/
theorem spiral_last_max {v : List ℕ} {e w : ℕ} (h : NF (v ++ [e] ++ [w]))
    (hw : ∀ x ∈ v ++ [e], w < x) : ∀ x ∈ v, x < e := by
  intro x hx
  by_contra hxe
  have hxe : e ≤ x := by omega
  have hv : v ≠ [] := List.ne_nil_of_mem hx
  obtain ⟨m0, hm0, hle⟩ : ∃ m0 ∈ v, ∀ z ∈ v, z ≤ m0 :=
    ⟨maxOf v, maxOf_mem hv, fun z hz => le_maxOf hz⟩
  have hm0e : e ≤ m0 := hxe.trans (hle x hx)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm0
  refine nf_no_win (l := s) (m := t ++ [e]) (r := []) (x := m0) (y := w) ?_ (by simp) ?_
  · have : s ++ m0 :: t ++ [e] ++ [w] = s ++ m0 :: ((t ++ [e]) ++ w :: []) := by simp
    rwa [this] at h
  · intro z hz
    have hzw : w < z := hw z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    have hz0 : z ≤ m0 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl
      · exact hle z (by simp [hz])
      · exact hm0e
    unfold InR; omega

theorem eq_nil_or_snoc (u : List ℕ) : u = [] ∨ ∃ v e, u = v ++ [e] := by
  rcases List.eq_nil_or_concat u with h | ⟨v, e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v, e, by simpa using h⟩

theorem spiral_unique_aux : ∀ n : ℕ, ∀ (u u' : List ℕ) (w : ℕ), u.length ≤ n →
    NF (u ++ [w]) → NF (u' ++ [w]) →
    (((∀ x ∈ u, x < w) ∧ (∀ x ∈ u', x < w)) ∨ ((∀ x ∈ u, w < x) ∧ (∀ x ∈ u', w < x))) →
    (∀ x, x ∈ u ↔ x ∈ u') → u = u' := by
  intro n
  induction n with
  | zero =>
    intro u u' w hl _ _ _ hs
    have : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    rcases eq_nil_or_snoc u' with rfl | ⟨v', e', rfl⟩
    · rfl
    · exact absurd ((hs e').2 (by simp)) (by simp)
  | succ n ih =>
    intro u u' w hl h h' hw hs
    rcases eq_nil_or_snoc u with rfl | ⟨v, e, rfl⟩
    · rcases eq_nil_or_snoc u' with rfl | ⟨v', e', rfl⟩
      · rfl
      · exact absurd ((hs e').2 (by simp)) (by simp)
    · rcases eq_nil_or_snoc u' with rfl | ⟨v', e', rfl⟩
      · exact absurd ((hs e).1 (by simp)) (by simp)
      · have hv : v.length ≤ n := by simp at hl; omega
        have hnf : NF (v ++ [e]) := h.append_left
        have hnf' : NF (v' ++ [e']) := h'.append_left
        rcases hw with ⟨hw, hw'⟩ | ⟨hw, hw'⟩
        · have s1 := spiral_last_min h hw
          have s2 := spiral_last_min h' hw'
          have e1 : e' ≤ e := by
            have : e ∈ v' ++ [e'] := (hs e).1 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s2 e h1)
            · simp at h1; omega
          have e2 : e ≤ e' := by
            have : e' ∈ v ++ [e] := (hs e').2 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s1 e' h1)
            · simp at h1; omega
          have hee : e = e' := le_antisymm e2 e1
          subst hee
          have := ih v v' e hv hnf hnf' (Or.inr ⟨s1, s2⟩) (by
            intro x
            constructor
            · intro hx
              have := (hs x).1 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s1 x hx; omega
            · intro hx
              have := (hs x).2 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s2 x hx; omega)
          rw [this]
        · have s1 := spiral_last_max h hw
          have s2 := spiral_last_max h' hw'
          have e1 : e ≤ e' := by
            have : e ∈ v' ++ [e'] := (hs e).1 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s2 e h1)
            · simp at h1; omega
          have e2 : e' ≤ e := by
            have : e' ∈ v ++ [e] := (hs e').2 (by simp)
            rcases List.mem_append.1 this with h1 | h1
            · exact Nat.le_of_lt (s1 e' h1)
            · simp at h1; omega
          have hee : e = e' := le_antisymm e1 e2
          subst hee
          have := ih v v' e hv hnf hnf' (Or.inl ⟨s1, s2⟩) (by
            intro x
            constructor
            · intro hx
              have := (hs x).1 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s1 x hx; omega
            · intro hx
              have := (hs x).2 (by simp [hx])
              rcases List.mem_append.1 this with h1 | h1
              · exact h1
              · simp at h1; have := s2 x hx; omega)
          rw [this]

/-- **Uniqueness of spirals** (entries below `w`). -/
theorem spiral_unique_lt {u u' : List ℕ} {w : ℕ} (h : NF (u ++ [w])) (h' : NF (u' ++ [w]))
    (hu : ∀ x ∈ u, x < w) (hu' : ∀ x ∈ u', x < w) (hs : ∀ x, x ∈ u ↔ x ∈ u') : u = u' :=
  spiral_unique_aux u.length u u' w le_rfl h h' (Or.inl ⟨hu, hu'⟩) hs

/-- **Uniqueness of spirals** (entries above `w`). -/
theorem spiral_unique_gt {u u' : List ℕ} {w : ℕ} (h : NF (u ++ [w])) (h' : NF (u' ++ [w]))
    (hu : ∀ x ∈ u, w < x) (hu' : ∀ x ∈ u', w < x) (hs : ∀ x, x ∈ u ↔ x ∈ u') : u = u' :=
  spiral_unique_aux u.length u u' w le_rfl h h' (Or.inr ⟨hu, hu'⟩) hs

/-! ### Extremes of a normal form -/

theorem exists_two_of_count {a : ℕ} : ∀ {l : List ℕ}, 2 ≤ l.count a →
    ∃ A B C, l = A ++ a :: (B ++ a :: C)
  | [], h => by simp at h
  | y :: t, h => by
    by_cases hy : y = a
    · subst hy
      have h1 : 0 < t.count y := by
        simp only [List.count_cons, beq_self_eq_true, if_true] at h; omega
      obtain ⟨B, C, htc⟩ := List.append_of_mem (List.count_pos_iff.1 h1)
      exact ⟨[], B, C, by simp [htc]⟩
    · have h2 : 2 ≤ t.count a := by
        simp only [List.count_cons] at h
        have : (y == a) = false := by simpa using hy
        simp [this] at h; exact h
      obtain ⟨A, B, C, e⟩ := exists_two_of_count h2
      exact ⟨y :: A, B, C, by simp [e]⟩

/-- If the maximum `M` occurs twice (`n = A ++ M :: (B ++ M :: C)`) then a strictly smaller
minimum occurs exactly once. -/
theorem nf_min_unique {A B C : List ℕ} {m M : ℕ}
    (h : NF (A ++ M :: (B ++ M :: C)))
    (hmin : ∀ z ∈ A ++ M :: (B ++ M :: C), m ≤ z) (hmax : ∀ z ∈ A ++ M :: (B ++ M :: C), z ≤ M)
    (hmM : m ≠ M) (hmn : m ∈ A ++ M :: (B ++ M :: C)) :
    (A ++ M :: (B ++ M :: C)).count m = 1 := by
  have hA : m ∉ A := by
    intro hmA
    obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hmA
    refine nf_no_win (l := A1) (m := A2 ++ M :: B) (r := C) (x := m) (y := M) ?_ (by simp) ?_
    · have : A1 ++ m :: A2 ++ M :: (B ++ M :: C) = A1 ++ m :: ((A2 ++ M :: B) ++ M :: C) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  have hC : m ∉ C := by
    intro hmC
    obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hmC
    refine nf_no_win (l := A) (m := B ++ M :: C1) (r := C2) (x := M) (y := m) ?_ (by simp) ?_
    · have : A ++ M :: (B ++ M :: (C1 ++ m :: C2)) = A ++ M :: ((B ++ M :: C1) ++ m :: C2) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  have hB : m ∈ B := by
    simp only [List.mem_append, List.mem_cons] at hmn
    rcases hmn with h1 | h1 | h1 | h1 | h1
    · exact absurd h1 hA
    · exact absurd h1 hmM
    · exact h1
    · exact absurd h1 hmM
    · exact absurd h1 hC
  obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hB
  have hB1 : B1 = [] := by
    by_contra hne
    refine nf_no_win (l := A) (m := B1) (r := B2 ++ M :: C) (x := M) (y := m) ?_ hne ?_
    · have : A ++ M :: (B1 ++ m :: B2 ++ M :: C) = A ++ M :: (B1 ++ m :: (B2 ++ M :: C)) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  have hB2 : B2 = [] := by
    by_contra hne
    refine nf_no_win (l := A ++ M :: B1) (m := B2) (r := C) (x := m) (y := M) ?_ hne ?_
    · have : A ++ M :: (B1 ++ m :: B2 ++ M :: C) = (A ++ M :: B1) ++ m :: (B2 ++ M :: C) := by
        simp
      rwa [this] at h
    · intro z hz
      have h1 := hmin z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      have h2 := hmax z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
      unfold InR; omega
  subst hB1; subst hB2
  have h0A : A.count m = 0 := List.count_eq_zero.2 hA
  have h0C : C.count m = 0 := List.count_eq_zero.2 hC
  simp [List.count_append, List.count_cons, h0A, h0C, hmM.symm]

theorem nf_count_aux {n : List ℕ} (h : NF n) {m M : ℕ} (hmin : ∀ z ∈ n, m ≤ z)
    (hmax : ∀ z ∈ n, z ≤ M) (hmn : m ∈ n) (hMn : M ∈ n) (h1 : n.count M ≠ 1) :
    n.count m = 1 := by
  have hpos : 0 < n.count M := List.count_pos_iff.2 hMn
  obtain ⟨A, B, C, hn⟩ := exists_two_of_count (a := M) (l := n) (by omega)
  subst hn
  by_cases hmM : m = M
  · exfalso
    subst hmM
    have hall : ∀ z ∈ A ++ m :: (B ++ m :: C), z = m := fun z hz => by
      have := hmin z hz; have := hmax z hz; omega
    by_cases hB : B = []
    · subst hB
      exact nf_no_dup (l := A) (r := C) (x := m) (by simpa using h)
    · refine nf_no_win h hB ?_
      intro z hz
      have := hall z (by simp [hz])
      rw [InR.self_iff]; exact this
  · exact nf_min_unique h hmin hmax hmM hmn

/-- A non-empty normal form contains its minimum exactly once, or its maximum exactly once. -/
theorem nf_count_extreme {n : List ℕ} (h : NF n) (hne : n ≠ []) :
    n.count (minOf n) = 1 ∨ n.count (maxOf n) = 1 := by
  by_cases h1 : n.count (maxOf n) = 1
  · exact Or.inr h1
  · exact Or.inl (nf_count_aux h (fun z hz => minOf_le hz) (fun z hz => le_maxOf hz)
      (minOf_mem hne) (maxOf_mem hne) h1)

theorem decomp_of_count_one {n : List ℕ} {a : ℕ} (h : n.count a = 1) :
    ∃ P Q, n = P ++ a :: Q ∧ a ∉ P ∧ a ∉ Q := by
  obtain ⟨P, Q, e⟩ := List.append_of_mem (List.count_pos_iff.1 (by omega : 0 < n.count a))
  refine ⟨P, Q, e, ?_, ?_⟩
  · intro hP
    have := List.count_pos_iff.2 hP
    rw [e] at h; simp [List.count_append, List.count_cons] at h; omega
  · intro hQ
    have := List.count_pos_iff.2 hQ
    rw [e] at h; simp [List.count_append, List.count_cons] at h; omega

/-- **The extreme lemma**: in a non-empty normal form, the minimum or the maximum occurs exactly
once, so `n = P ++ m :: Q` with `m` strictly below (resp. above) everything else. -/
theorem nf_extreme_decomp {n : List ℕ} (h : NF n) (hne : n ≠ []) :
    (∃ P m Q, n = P ++ m :: Q ∧ (∀ x ∈ P, m < x) ∧ (∀ x ∈ Q, m < x)) ∨
    (∃ P M Q, n = P ++ M :: Q ∧ (∀ x ∈ P, x < M) ∧ (∀ x ∈ Q, x < M)) := by
  rcases nf_count_extreme h hne with h1 | h1
  · left
    obtain ⟨P, Q, e, hP, hQ⟩ := decomp_of_count_one h1
    refine ⟨P, minOf n, Q, e, fun x hx => ?_, fun x hx => ?_⟩
    · have := minOf_le (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ minOf n := fun h => hP (h ▸ hx)
      omega
    · have := minOf_le (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ minOf n := fun h => hQ (h ▸ hx)
      omega
  · right
    obtain ⟨P, Q, e, hP, hQ⟩ := decomp_of_count_one h1
    refine ⟨P, maxOf n, Q, e, fun x hx => ?_, fun x hx => ?_⟩
    · have := le_maxOf (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ maxOf n := fun h => hP (h ▸ hx)
      omega
    · have := le_maxOf (a := n) (x := x) (by rw [e]; simp [hx])
      have : x ≠ maxOf n := fun h => hQ (h ▸ hx)
      omega

/-! ### Lemma 3.3 (ii): the length bound -/

/-- The bounded form of Lemma 3.3 (ii). -/
theorem typical_length_le' {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) :
    (typical a).length ≤ 2 * L + 1 :=
  nf_length_le (nf_typical a) ((typical_upper_iff a L).2 h)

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

theorem S_norm (q : CT) : (norm q).S = q.S := by
  cases q with
  | node S y ks => rw [norm_node']; exact normF_S _ _ _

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

theorem prof_node (B X : Finset ℕ) (ks : List RT) :
    prof B (.node X ks) = .node (X ∩ B) [X.card] (ks.map (prof B)) := by
  have h : ∀ ks : List RT, profL B ks = ks.map (prof B) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [profL, ih]
  simp [prof, h]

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

/-! ## the sorting commutes with `charF` -/

/-! ## the case analysis of `analyzeNode` -/

theorem analyzeL_eq (B : Finset ℕ) : ∀ ks : List RT, analyzeL B ks = ks.map (fun k => (k, analyze B k))
  | [] => rfl
  | k :: ks => by simp [analyzeL, analyzeL_eq B ks]

theorem analyze_node (B X : Finset ℕ) (ks : List RT) :
    analyze B (.node X ks) = analyzeNode B X (ks.map (fun k => (k, analyze B k))) := by
  simp [analyze, analyzeL_eq]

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

theorem Dom.ne_nil_left {a b : List ℕ} (h : Dom a b) (hb : b ≠ []) : a ≠ [] := by
  rintro rfl
  obtain ⟨a', b', ha, hb', hle⟩ := h
  rw [ext_nil_iff] at ha
  subst ha
  have : b' = [] := List.length_eq_zero_iff.1 (by simpa using (LeSeq.length_eq hle).symm)
  subst this
  exact hb (ext_nil_right.1 hb')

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
theorem DomC.refl : ∀ c : CT, DomC c c
  | node S y ks => ⟨rfl, Dom.refl y, DomCL.refl ks⟩
theorem DomCL.refl : ∀ l : List CT, DomCL l l
  | [] => trivial
  | k :: ks => ⟨DomC.refl k, DomCL.refl ks⟩
end

mutual
theorem DomC.trans_rec : ∀ {a b c : CT}, DomC a b → DomC b c → DomC a c
  | node S y ks, node S' y' ks', node S'' y'' ks'', h1, h2 =>
    ⟨h1.1.trans h2.1, Dom.trans h1.2.1 h2.2.1, DomCL.trans_rec h1.2.2 h2.2.2⟩
theorem DomCL.trans_rec : ∀ {a b c : List CT}, DomCL a b → DomCL b c → DomCL a c
  | [], [], [], _, _ => trivial
  | k :: ks, k' :: ks', k'' :: ks'', h1, h2 => ⟨DomC.trans_rec h1.1 h2.1, DomCL.trans_rec h1.2 h2.2⟩
end

theorem DomC.trans_pair : (type_of% @DomC.trans_rec) ∧ (type_of% @DomCL.trans_rec) :=
  ⟨@DomC.trans_rec, @DomCL.trans_rec⟩

theorem DomC.trans : type_of% @DomC.trans_rec := DomC.trans_pair.1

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

theorem domCB_iff_pair : (type_of% @domCB_iff_aux_rec) ∧ (type_of% @domCBL_iff_aux_rec) :=
  ⟨@domCB_iff_aux_rec, @domCBL_iff_aux_rec⟩

theorem domCB_iff {a b : CT} : domCB a b = true ↔ DomC a b := domCB_iff_pair.1 a b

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

/-! ## `joinC_mono` -/

theorem CT.DomCL.length_eq : ∀ {a b : List CT}, DomCL a b → a.length = b.length
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by simp [CT.DomCL.length_eq h.2]

/-- Lemma 3.13 for the run sequences of the join. -/
theorem joinSeq_mono {y y' z z' : List ℕ} {s kmax : ℕ} (hy : Dom y y') (hz : Dom z z')
    {d' : List ℕ}
    (hd' : d' ∈ (((ringTypList y' z').map (fun d => d.map (· - s))).dedup.filter (fun d => d.all (· ≤ kmax)))) :
    ∃ d ∈ (((ringTypList y z).map (fun d => d.map (· - s))).dedup.filter (fun d => d.all (· ≤ kmax))),
      Dom d d' := by
  rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd'
  obtain ⟨⟨e', he', rfl⟩, hall⟩ := hd'
  have he'' := mem_ringTypList.1 he'
  have hy'ne : y' ≠ [] := by
    rintro rfl; simp [ringTyp] at he''
  obtain ⟨e0, ⟨u, v, hu, hv, hl, rfl⟩, rfl⟩ := (mem_ringTyp hy'ne).1 he''
  have h1 : Dom y u := hy.trans (domEquiv_of_ext hu).2
  have h2 : Dom z v := hz.trans (domEquiv_of_ext hv).2
  obtain ⟨y₀, hy₀, hdom⟩ := RingSum.dom_of_dom hl h1 h2
  have hyne : y ≠ [] := hy.ne_nil_left hy'ne
  have hd0 : typical y₀ ∈ ringTyp y z := (mem_ringTyp hyne).2 ⟨y₀, hy₀, rfl⟩
  have hdom' : Dom (typical y₀) (typical (zadd u v)) := dom_typical_iff.1 hdom
  refine ⟨(typical y₀).map (· - s), ?_, hdom'.map_mono (fun x y h => Nat.sub_le_sub_right h s)⟩
  rw [List.mem_filter, List.mem_dedup, List.mem_map]
  refine ⟨⟨typical y₀, mem_ringTypList.2 hd0, rfl⟩, ?_⟩
  rw [List.all_eq_true] at hall ⊢
  intro x hx
  obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, hw, hzw⟩ := hdom'.exists_le hz0
  have := hall (w - s) (List.mem_map.2 ⟨w, hw, rfl⟩)
  simp only [decide_eq_true_eq] at this ⊢
  omega

mutual
theorem joinC_mono_aux_rec (kmax : ℕ) : ∀ (a a' b b' : CT), DomC a a' → DomC b b' →
    ∀ c' ∈ joinC kmax a' b', ∃ c ∈ joinC kmax a b, DomC c c'
  | node S y ks, node S' y' ks', node T z kt, node T' z' kt', ha, hb, c', hc => by
    obtain ⟨rfl, hy, hks⟩ := ha
    obtain ⟨rfl, hz, hkt⟩ := hb
    by_cases hcond : S = T ∧ ks'.length = kt'.length
    · unfold joinC at hc
      rw [if_pos hcond] at hc
      simp only [List.mem_flatMap, List.mem_map] at hc
      obtain ⟨kk', hkk', d', hd', rfl⟩ := hc
      obtain ⟨kk, hkk, hdkk⟩ := joinKids_mono_aux_rec kmax ks ks' kt kt' hks hkt kk' hkk'
      obtain ⟨d, hd, hdom⟩ := joinSeq_mono hy hz hd'
      refine ⟨node S d kk, ?_, rfl, hdom, hdkk⟩
      unfold joinC
      rw [if_pos ⟨hcond.1, by rw [hks.length_eq, hkt.length_eq]; exact hcond.2⟩]
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨kk, hkk, d, hd, rfl⟩
    · unfold joinC at hc
      rw [if_neg hcond] at hc
      simp at hc
theorem joinKids_mono_aux_rec (kmax : ℕ) : ∀ (ks ks' kt kt' : List CT), DomCL ks ks' → DomCL kt kt' →
    ∀ kk' ∈ joinKids kmax ks' kt', ∃ kk ∈ joinKids kmax ks kt, DomCL kk kk'
  | [], [], [], [], _, _, kk', h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h
    exact ⟨[], by simp [joinKids], trivial⟩
  | k :: ks, k' :: ks', l :: kt, l' :: kt', ha, hb, kk', h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c', hc', kk'', hkk'', rfl⟩ := h
    obtain ⟨c, hc, hdc⟩ := joinC_mono_aux_rec kmax k k' l l' ha.1 hb.1 c' hc'
    obtain ⟨kk, hkk, hdk⟩ := joinKids_mono_aux_rec kmax ks ks' kt kt' ha.2 hb.2 kk'' hkk''
    refine ⟨c :: kk, ?_, hdc, hdk⟩
    simp only [joinKids, List.mem_flatMap, List.mem_map]
    exact ⟨c, hc, kk, hkk, rfl⟩
  | [], [], _ :: _, _ :: _, _, hb, _, h => by simp [joinKids] at h
  | [], [], [], _ :: _, _, hb, _, h => by exact absurd hb (by simp [DomCL])
  | [], [], _ :: _, [], _, hb, _, h => by exact absurd hb (by simp [DomCL])
  | [], _ :: _, _, _, ha, _, _, _ => by exact absurd ha (by simp [DomCL])
  | _ :: _, [], _, _, ha, _, _, _ => by exact absurd ha (by simp [DomCL])
  | _ :: _, _ :: _, [], _ :: _, _, hb, _, _ => by exact absurd hb (by simp [DomCL])
  | _ :: _, _ :: _, _ :: _, [], _, hb, _, _ => by exact absurd hb (by simp [DomCL])
  | _ :: _, _ :: _, [], [], _, _, _, h => by simp [joinKids] at h
end

theorem joinC_mono_aux_pair : (type_of% @joinC_mono_aux_rec) ∧ (type_of% @joinKids_mono_aux_rec) :=
  ⟨@joinC_mono_aux_rec, @joinKids_mono_aux_rec⟩

theorem joinC_mono_aux : type_of% @joinC_mono_aux_rec := joinC_mono_aux_pair.1

/-- Lemma 3.13 lifted to characteristics. -/
theorem joinC_mono (kmax : ℕ) {a a' b b' : CT} (ha : DomC a a') (hb : DomC b b') :
    ∀ c' ∈ CT.joinC kmax a' b', ∃ c ∈ CT.joinC kmax a b, DomC c c' :=
  joinC_mono_aux kmax a a' b b' ha hb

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

/-! ## canonical analyses -/

/-! ## the inverse -/

/-! ## the reassembled analysis is the same tree up to the order of the kids -/

/-! ### `Conn` is invariant under this rearrangement -/

end Lax689794Proofs.Chars

end SourceModule22

-- Lax689794Proofs.Chars.CountRuns
section SourceModule23

/-!
# Counting characteristics (1): a well-formed characteristic has at most `(2b+2)²` runs

`CT.Wf.count_le : t.count ≤ runBound B.card` (`PLAN.md §d`).  The proof is by a potential argument on the run tree:

* `leaves t` is the number of leaf runs.  A non-root leaf run owns a vertex (`Good`: its label is not inside its
  parent's), the kids of a run own disjoint sets of vertices (`Conn`): `leaves t ≤ |verts t \ t.S|` for a
  non-leaf run `t` (`leaves_le_of_kids_ne_nil`);
* `φ t = |verts t| + |verts t \ t.S|` never increases when going to a kid, and **strictly decreases** when
  going to the only kid of a run (`Good`: its label differs; a vertex leaves, or a vertex enters), because
  `v ∈ S`, `v ∈ verts k` ⇒ `v ∈ k.S` (`Conn`);
* by induction, `count t + (p + 1) ≤ 2 · leaves t · (p + 1)` for all `p ≥ φ t` (`count_add_le`), i.e.
  `count t ≤ (2 L − 1)(φ + 1)`; with `L ≤ b`, `φ ≤ 2b` this is `count ≤ 2b (2b + 1) ≤ (2b + 2)²`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## an induction principle and the list views -/

/-- Structural induction over the nested inductive `CT`. -/
theorem ind {P : CT → Prop} (h : ∀ S y ks, (∀ k ∈ ks, P k) → P (.node S y ks)) (t : CT) : P t := by
  refine CT.rec (motive_1 := P) (motive_2 := fun ks => ∀ k ∈ ks, P k) ?_ ?_ ?_ t
  · intro S y ks ih
    exact h S y ks ih
  · intro k hk
    simp at hk
  · intro k ks ihk ihks x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ihk
    · exact ihks x hx

theorem mem_verts_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} {v : ℕ} :
    v ∈ verts (.node S y ks) ↔ v ∈ S ∨ ∃ k ∈ ks, v ∈ verts k := by
  simp [verts, mem_vertsL]

theorem subset_verts (t : CT) : t.S ⊆ t.verts := by
  cases t with
  | node S y ks => intro v hv; exact mem_verts_node.2 (Or.inl hv)

theorem verts_subset_of_mem {S : Finset ℕ} {y : List ℕ} {ks : List CT} {k : CT} (hk : k ∈ ks) :
    k.verts ⊆ (CT.node S y ks).verts := by
  intro v hv
  exact mem_verts_node.2 (Or.inr ⟨k, hk, hv⟩)

theorem goodL_iff {B : Finset ℕ} {ks : List CT} : GoodL B ks ↔ ∀ k ∈ ks, Good B k := by
  induction ks with
  | nil => simp [GoodL]
  | cons k ks ih => simp [GoodL, ih]

theorem connL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The local facts of `Good` that the counting uses. -/
theorem Good.leaf_kids {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k ∈ ks, k.kids = [] → ¬ k.S ⊆ S := by
  unfold Good at h; exact h.2.2.2.2.2.1

theorem Good.single_kid {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k, ks = [k] → k.S ≠ S := by
  unfold Good at h; exact h.2.2.2.2.2.2.1

theorem Good.kids {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    ∀ k ∈ ks, Good B k := by
  unfold Good at h; exact goodL_iff.1 h.2.2.2.2.2.2.2.2

theorem Good.label_sub {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) : S ⊆ B := by
  unfold Good at h; exact h.1

theorem Conn.kids {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ∀ k ∈ ks, Conn k := by
  unfold Conn at h; exact connL_iff.1 h.1

theorem Conn.down {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S := by
  unfold Conn at h; exact h.2.1

theorem Conn.disj {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Conn (.node S y ks)) :
    ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S) := by
  unfold Conn at h; exact h.2.2

/-! ## leaves -/

mutual
/-- Number of leaf runs. -/
def leaves : CT → ℕ
  | node _ _ ks => if ks.isEmpty then 1 else leavesL ks
def leavesL : List CT → ℕ
  | [] => 0
  | k :: ks => leaves k + leavesL ks
end

theorem leaves_pos (t : CT) : 1 ≤ leaves t := by
  induction t using ind with
  | h S y ks ih =>
    unfold leaves
    cases ks with
    | nil => simp
    | cons k ks =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, leavesL]
      have := ih k (by simp)
      omega

theorem leaves_node_nil (S : Finset ℕ) (y : List ℕ) : leaves (.node S y []) = 1 := by
  simp [leaves]

theorem leaves_node_single (S : Finset ℕ) (y : List ℕ) (k : CT) : leaves (.node S y [k]) = leaves k := by
  simp [leaves, leavesL]

theorem leaves_node_ne_nil (S : Finset ℕ) (y : List ℕ) (ks : List CT) (h : ks ≠ []) :
    leaves (.node S y ks) = leavesL ks := by
  cases ks with
  | nil => exact absurd rfl h
  | cons k ks => simp [leaves]

/-! ### the number of leaves -/

theorem leavesL_le {S : Finset ℕ} : ∀ {ks : List CT},
    ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S) →
    (∀ k ∈ ks, leaves k ≤ (k.verts \ S).card) → leavesL ks ≤ ((vertsL ks) \ S).card
  | [], _, _ => by simp [leavesL, vertsL]
  | k :: ks, hp, hl => by
    have hp' := List.pairwise_cons.1 hp
    have h1 := hl k (by simp)
    have h2 := leavesL_le hp'.2 (fun k' hk' => hl k' (by simp [hk']))
    have hdisj : Disjoint (k.verts \ S) ((vertsL ks) \ S) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_sdiff] at hv1 hv2
      obtain ⟨k', hk', hv'⟩ := mem_vertsL.1 hv2.1
      exact hv1.2 (hp'.1 k' hk' v hv1.1 hv')
    have hunion : (vertsL (k :: ks)) \ S = (k.verts \ S) ∪ ((vertsL ks) \ S) := by
      simp [vertsL, Finset.union_sdiff_distrib]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    simp only [leavesL]
    omega

/-- A kid of a run with label `S` has at most as many leaves as vertices it owns. -/
theorem leaves_le_owned {B S : Finset ℕ} {k : CT}
    (hg : Good B k) (hc : Conn k) (hleaf : k.kids = [] → ¬ k.S ⊆ S)
    (hdown : ∀ v ∈ S, v ∈ verts k → v ∈ k.S)
    (hrec : k.kids ≠ [] → leaves k ≤ (k.verts \ k.S).card) :
    leaves k ≤ (k.verts \ S).card := by
  by_cases hk : k.kids = []
  · have hn := hleaf hk
    rw [Finset.subset_iff] at hn
    push Not at hn
    obtain ⟨v, hv, hvS⟩ := hn
    have : 1 ≤ (k.verts \ S).card := by
      apply Finset.card_pos.2
      exact ⟨v, Finset.mem_sdiff.2 ⟨subset_verts k hv, hvS⟩⟩
    have hl : leaves k = 1 := by
      cases k with
      | node S' y ks => simp only [kids] at hk; subst hk; exact leaves_node_nil _ _
    omega
  · refine le_trans (hrec hk) (Finset.card_le_card ?_)
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨hv.1, fun hS => hv.2 (hdown v hS hv.1)⟩

/-- **Leaves are owned**: a non-leaf run has at most as many leaf runs as vertices outside its label. -/
theorem leaves_le_of_kids_ne_nil {B : Finset ℕ} (t : CT) :
    Good B t → Conn t → t.kids ≠ [] → leaves t ≤ (t.verts \ t.S).card := by
  induction t using ind with
  | h S y ks ih =>
    intro hg hc hne
    have hne' : ks ≠ [] := hne
    rw [leaves_node_ne_nil S y ks hne']
    have hkids := fun k hk => leaves_le_owned (S := S) (hg.kids k hk) (hc.kids k hk) (hg.leaf_kids k hk)
      (hc.down k hk) (fun hne2 => ih k hk (hg.kids k hk) (hc.kids k hk) hne2)
    refine le_trans (leavesL_le hc.disj hkids) ?_
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨?_, hv.2⟩
    obtain ⟨k, hk, hvk⟩ := mem_vertsL.1 hv.1
    exact verts_subset_of_mem hk hvk

/-! ## the potential -/

/-- `φ t = |verts t| + |verts t \ t.S|`. -/
def phi (t : CT) : ℕ := t.verts.card + (t.verts \ t.S).card

theorem phi_kid_le {S : Finset ℕ} {y : List ℕ} {ks : List CT} (hc : Conn (.node S y ks)) {k : CT} (hk : k ∈ ks) :
    phi k ≤ phi (.node S y ks) := by
  unfold phi
  have h1 : k.verts.card ≤ (CT.node S y ks).verts.card := Finset.card_le_card (verts_subset_of_mem hk)
  have h2 : (k.verts \ k.S).card ≤ ((CT.node S y ks).verts \ (CT.node S y ks).S).card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    refine ⟨verts_subset_of_mem hk hv.1, fun hS => hv.2 (hc.down k hk v hS hv.1)⟩
  omega

theorem phi_single_lt {S : Finset ℕ} {y : List ℕ} {k : CT} (hc : Conn (.node S y [k])) (hne : k.S ≠ S) :
    phi k < phi (.node S y [k]) := by
  have hk : k ∈ [k] := by simp
  have hdown := hc.down k hk
  have hsub2 : k.verts \ k.S ⊆ (CT.node S y [k]).verts \ S := by
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨verts_subset_of_mem hk hv.1, fun hS => hv.2 (hdown v hS hv.1)⟩
  have h1 : k.verts.card ≤ (CT.node S y [k]).verts.card := Finset.card_le_card (verts_subset_of_mem hk)
  unfold phi
  show k.verts.card + (k.verts \ k.S).card <
    (CT.node S y [k]).verts.card + ((CT.node S y [k]).verts \ S).card
  by_cases hout : ∃ v ∈ S, v ∉ k.S
  · obtain ⟨v, hv, hvk⟩ := hout
    have hvt : v ∈ (CT.node S y [k]).verts := mem_verts_node.2 (Or.inl hv)
    have hnk : v ∉ k.verts := fun hvv => hvk (hdown v hv hvv)
    have : k.verts.card < (CT.node S y [k]).verts.card :=
      Finset.card_lt_card ⟨verts_subset_of_mem hk, fun hh => hnk (hh hvt)⟩
    have h2 := Finset.card_le_card hsub2
    omega
  · push Not at hout
    have : ∃ v ∈ k.S, v ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.Subset.antisymm hcon hout)
    obtain ⟨v, hvk, hvS⟩ := this
    have hvt : v ∈ (CT.node S y [k]).verts \ S :=
      Finset.mem_sdiff.2 ⟨verts_subset_of_mem hk (subset_verts k hvk), hvS⟩
    have hnk : v ∉ k.verts \ k.S := fun hh => (Finset.mem_sdiff.1 hh).2 hvk
    have : (k.verts \ k.S).card < ((CT.node S y [k]).verts \ S).card :=
      Finset.card_lt_card ⟨hsub2, fun hh => hnk (hh hvt)⟩
    omega

/-! ## the count -/

theorem count_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : count (.node S y ks) = 1 + countL ks := rfl

theorem countL_add_le {q : ℕ} : ∀ {ks : List CT}, (∀ k ∈ ks, count k + q ≤ 2 * leaves k * q) →
    countL ks + ks.length * q ≤ 2 * leavesL ks * q
  | [], _ => by simp [countL, leavesL]
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := countL_add_le (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    simp only [countL, leavesL, List.length_cons]
    nlinarith

theorem arith_single {c L p : ℕ} (hL : 1 ≤ L) (_hp : 1 ≤ p) (h : c + p ≤ 2 * L * p) :
    1 + c + (p + 1) ≤ 2 * L * (p + 1) := by
  nlinarith

theorem arith_branch {c L p r : ℕ} (hr : 2 ≤ r) (h : c + r * (p + 1) ≤ 2 * L * (p + 1)) :
    1 + c + (p + 1) ≤ 2 * L * (p + 1) := by
  nlinarith

theorem count_add_le {B : Finset ℕ} (t : CT) :
    Good B t → Conn t → ∀ p, phi t ≤ p → count t + (p + 1) ≤ 2 * leaves t * (p + 1) := by
  induction t using ind with
  | h S y ks ih =>
    intro hg hc p hp
    rw [count_node]
    match ks, ih, hg, hc, hp with
    | [], _, _, _, _ =>
      simp only [countL, leaves_node_nil]
      omega
    | [k], ih, hg, hc, hp =>
      have hne := hg.single_kid k rfl
      have hlt := phi_single_lt hc hne
      have hp1 : 1 ≤ p := by omega
      have := ih k (by simp) (hg.kids k (by simp)) (hc.kids k (by simp)) (p - 1) (by omega)
      have hp' : p - 1 + 1 = p := by omega
      rw [hp'] at this
      rw [leaves_node_single]
      simp only [countL]
      exact arith_single (leaves_pos k) hp1 (by omega)
    | k₁ :: k₂ :: ks, ih, hg, hc, hp =>
      have hall : ∀ k ∈ k₁ :: k₂ :: ks, count k + (p + 1) ≤ 2 * leaves k * (p + 1) := by
        intro k hk
        exact ih k hk (hg.kids k hk) (hc.kids k hk) p
          (le_trans (phi_kid_le hc hk) hp)
      have hsum := countL_add_le hall
      rw [leaves_node_ne_nil _ _ _ (by simp)]
      exact arith_branch (r := (k₁ :: k₂ :: ks).length) (by simp) hsum

theorem Wf.count_le_aux {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) :
    t.count + (t.phi + 1) ≤ 2 * leaves t * (t.phi + 1) :=
  count_add_le t h.good h.conn _ le_rfl

theorem arith_final {c L p b : ℕ} (hL : L ≤ b) (hp : p ≤ 2 * b) (h : c + (p + 1) ≤ 2 * L * (p + 1)) :
    c ≤ runBound b := by
  unfold runBound
  have h1 : 2 * L * (p + 1) ≤ 2 * b * (2 * b + 1) := by
    apply Nat.mul_le_mul
    · omega
    · omega
  nlinarith

/-- **Counting the runs.**  A well-formed characteristic over a boundary of `b` vertices has at most `(2b+2)²`
runs. -/
theorem Wf.count_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) : t.count ≤ runBound B.card := by
  by_cases hk : t.kids = []
  · have hc : t.count = 1 := by
      cases t with
      | node S y ks => simp only [kids] at hk; subst hk; simp [count, countL]
    rw [hc]
    unfold runBound
    nlinarith
  · have hL : leaves t ≤ B.card := by
      refine le_trans (leaves_le_of_kids_ne_nil (B := B) t h.good h.conn hk) ?_
      rw [← h.verts_eq]
      exact le_trans (Finset.card_le_card Finset.sdiff_subset) le_rfl
    have hp : t.phi ≤ 2 * B.card := by
      unfold phi
      have h1 : (t.verts \ t.S).card ≤ t.verts.card := Finset.card_le_card Finset.sdiff_subset
      rw [h.verts_eq] at h1 ⊢
      omega
    exact arith_final hL hp h.count_le_aux

end CT

end Lax689794Proofs.Chars

end SourceModule23

-- Lax689794Proofs.Chars.CountTables
section SourceModule24

/-! ### `Lax689794Proofs.Seq.Count` -/

section

/-!
# Lemma 3.5: the number of typical sequences (Bodlaender–Kloks)

`typicalSeqs L` is the finite set of non-empty typical sequences with entries in `{0, …, L}`
(the sequences `τ a` for non-empty `a` over `{0, …, L}`).  It is computable: all lists over
`{0, …, L}` of length `≤ 2 L + 1` are enumerated (this is complete by Lemma 3.3 (ii)) and
filtered by `typical l = l`.

`card_typicalSeqs_le : 3 * (typicalSeqs L).card ≤ 8 * 4 ^ L` (the paper: at most `8/3 · 2^{2L}`).
The proof follows the paper's idea: a non-empty normal form `n` contains its minimum `m` exactly
once, `n = P ++ m :: Q`, or its maximum exactly once; then `n` is determined by `m` together with
the *sets* of values of `P` and `Q` (uniqueness of spirals), which gives an injection into a set
of cardinality `Σ_m 4^{L-m}` (resp. `Σ_M 4^M`).
-/

namespace Lax689794Proofs.Seq

/-! ### The enumeration -/

/-- All lists of length exactly `n` over `{0, …, L}`. -/
def listsLen (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((Finset.range (L + 1)) ×ˢ listsLen L n).image (fun p => p.1 :: p.2)

theorem mem_listsLen {L n : ℕ} {l : List ℕ} :
    l ∈ listsLen L n ↔ l.length = n ∧ ∀ x ∈ l, x ≤ L := by
  induction n generalizing l with
  | zero =>
    simp only [listsLen, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
  | succ n ih =>
    simp only [listsLen, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, t, ⟨ha, ht⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 ht
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons a t =>
        refine ⟨a, t, ⟨?_, ih.2 ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩⟩, rfl⟩
        have := h2 a (by simp); omega

/-- The non-empty typical sequences with entries in `{0, …, L}`. -/
def typicalSeqs (L : ℕ) : Finset (List ℕ) :=
  ((Finset.range (2 * L + 2)).biUnion (listsLen L)).filter (fun l => l ≠ [] ∧ typical l = l)

/-- Membership in `typicalSeqs`. -/
theorem mem_typicalSeqs {L : ℕ} {l : List ℕ} :
    l ∈ typicalSeqs L ↔ l ≠ [] ∧ (∀ x ∈ l, x ≤ L) ∧ typical l = l := by
  unfold typicalSeqs
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_listsLen]
  constructor
  · rintro ⟨⟨n, -, -, hb⟩, h1, h2⟩; exact ⟨h1, hb, h2⟩
  · rintro ⟨h1, hb, h2⟩
    refine ⟨⟨l.length, ?_, rfl, hb⟩, h1, h2⟩
    have := typical_length_le' hb
    rw [h2] at this; omega

theorem nf_of_mem_typicalSeqs {L : ℕ} {l : List ℕ} (h : l ∈ typicalSeqs L) : NF l :=
  isTypical_iff_nf.1 (mem_typicalSeqs.1 h).2.2

/-! ### The injection -/

/-- The code of a normal form whose minimum is unique: `(m, set of P, set of Q)`. -/
def RelMin (n : List ℕ) (c : Σ _ : ℕ, Finset ℕ × Finset ℕ) : Prop :=
  ∃ P m Q, n = P ++ m :: Q ∧ (∀ x ∈ P, m < x) ∧ (∀ x ∈ Q, m < x) ∧
    c = ⟨m, (P.toFinset, Q.toFinset)⟩

/-- The code of a normal form whose maximum is unique. -/
def RelMax (n : List ℕ) (c : Σ _ : ℕ, Finset ℕ × Finset ℕ) : Prop :=
  ∃ P M Q, n = P ++ M :: Q ∧ (∀ x ∈ P, x < M) ∧ (∀ x ∈ Q, x < M) ∧
    c = ⟨M, (P.toFinset, Q.toFinset)⟩

theorem nf_split_left {P Q : List ℕ} {m : ℕ} (h : NF (P ++ m :: Q)) : NF (P ++ [m]) := by
  have : P ++ m :: Q = (P ++ [m]) ++ Q := by simp
  rw [this] at h; exact h.append_left

theorem nf_split_right {P Q : List ℕ} {m : ℕ} (h : NF (P ++ m :: Q)) : NF (Q.reverse ++ [m]) := by
  have := nf_reverse h.append_right
  simpa using this

theorem code_eq {m m' : ℕ} {a b a' b' : Finset ℕ}
    (h : (⟨m, (a, b)⟩ : Σ _ : ℕ, Finset ℕ × Finset ℕ) = ⟨m', (a', b')⟩) :
    m = m' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq] at h3
  exact ⟨h1, h3.1, h3.2⟩

theorem mem_iff_of_toFinset_eq {u u' : List ℕ} (h : u.toFinset = u'.toFinset) (x : ℕ) :
    x ∈ u ↔ x ∈ u' := by
  rw [← List.mem_toFinset, ← List.mem_toFinset, h]

theorem relMin_subsingleton {n n' : List ℕ} {c : Σ _ : ℕ, Finset ℕ × Finset ℕ}
    (h : NF n) (h' : NF n') (r : RelMin n c) (r' : RelMin n' c) : n = n' := by
  obtain ⟨P, m, Q, rfl, hP, hQ, rfl⟩ := r
  obtain ⟨P', m', Q', rfl, hP', hQ', hc⟩ := r'
  obtain ⟨rfl, hc1, hc2⟩ := code_eq hc
  have e1 : P = P' :=
    spiral_unique_gt (nf_split_left h) (nf_split_left h') hP hP'
      (mem_iff_of_toFinset_eq hc1)
  have e2 : Q.reverse = Q'.reverse :=
    spiral_unique_gt (nf_split_right h) (nf_split_right h')
      (fun x hx => hQ x (List.mem_reverse.1 hx)) (fun x hx => hQ' x (List.mem_reverse.1 hx))
      (fun x => by
        rw [List.mem_reverse, List.mem_reverse]; exact mem_iff_of_toFinset_eq hc2 x)
  rw [e1, List.reverse_inj.1 e2]

theorem relMax_subsingleton {n n' : List ℕ} {c : Σ _ : ℕ, Finset ℕ × Finset ℕ}
    (h : NF n) (h' : NF n') (r : RelMax n c) (r' : RelMax n' c) : n = n' := by
  obtain ⟨P, m, Q, rfl, hP, hQ, rfl⟩ := r
  obtain ⟨P', m', Q', rfl, hP', hQ', hc⟩ := r'
  obtain ⟨rfl, hc1, hc2⟩ := code_eq hc
  have e1 : P = P' :=
    spiral_unique_lt (nf_split_left h) (nf_split_left h') hP hP'
      (mem_iff_of_toFinset_eq hc1)
  have e2 : Q.reverse = Q'.reverse :=
    spiral_unique_lt (nf_split_right h) (nf_split_right h')
      (fun x hx => hQ x (List.mem_reverse.1 hx)) (fun x hx => hQ' x (List.mem_reverse.1 hx))
      (fun x => by
        rw [List.mem_reverse, List.mem_reverse]; exact mem_iff_of_toFinset_eq hc2 x)
  rw [e1, List.reverse_inj.1 e2]

/-- Codes with unique minimum `m`: `m ≤ L`, both sets inside `(m, L]`. -/
def codesMin (L : ℕ) : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ) :=
  (Finset.range (L + 1)).sigma
    (fun m => (Finset.Ioc m L).powerset ×ˢ (Finset.Ioc m L).powerset)

/-- Codes with unique maximum `M ≤ L`: both sets inside `[0, M)`. -/
def codesMax (L : ℕ) : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ) :=
  (Finset.range (L + 1)).sigma
    (fun M => (Finset.range M).powerset ×ˢ (Finset.range M).powerset)

theorem geom4 (L : ℕ) : 3 * ∑ i ∈ Finset.range (L + 1), 4 ^ i + 1 = 4 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ 4 (L + 1)]
    generalize 4 ^ (L + 1) = t at *
    omega

theorem card_codesMax (L : ℕ) : 3 * (codesMax L).card + 1 = 4 ^ (L + 1) := by
  unfold codesMax
  rw [Finset.card_sigma]
  have : ∀ M ∈ Finset.range (L + 1),
      ((Finset.range M).powerset ×ˢ (Finset.range M).powerset).card = 4 ^ M := by
    intro M _
    rw [Finset.card_product, Finset.card_powerset, Finset.card_range, ← mul_pow]
    rfl
  rw [Finset.sum_congr rfl this]
  exact geom4 L

theorem card_codesMin (L : ℕ) : 3 * (codesMin L).card + 1 = 4 ^ (L + 1) := by
  unfold codesMin
  rw [Finset.card_sigma]
  have : ∀ m ∈ Finset.range (L + 1),
      ((Finset.Ioc m L).powerset ×ˢ (Finset.Ioc m L).powerset).card = 4 ^ (L + 1 - 1 - m) := by
    intro m _
    rw [Finset.card_product, Finset.card_powerset, Nat.card_Ioc, ← mul_pow]
    congr 1
  rw [Finset.sum_congr rfl this, Finset.sum_range_reflect (fun i => 4 ^ i) (L + 1)]
  exact geom4 L

/-- The relation between a typical sequence and its code. -/
def CodeRel (n : List ℕ) : (Σ _ : ℕ, Finset ℕ × Finset ℕ) ⊕ (Σ _ : ℕ, Finset ℕ × Finset ℕ) → Prop :=
  Sum.elim (RelMin n) (RelMax n)

/-- **Lemma 3.5** (counting typical sequences): at most `8/3 · 4^L` (the paper: `8/3 · 2^{2L}`). -/
theorem card_typicalSeqs_le (L : ℕ) : 3 * (typicalSeqs L).card ≤ 8 * 4 ^ L := by
  have hcard : (typicalSeqs L).card ≤ ((codesMin L).disjSum (codesMax L)).card := by
    apply Finset.card_le_card_of_forall_subsingleton CodeRel
    · intro n hn
      have hmem := mem_typicalSeqs.1 hn
      have hnf := nf_of_mem_typicalSeqs hn
      rcases nf_extreme_decomp hnf hmem.1 with ⟨P, m, Q, rfl, hP, hQ⟩ | ⟨P, M, Q, rfl, hP, hQ⟩
      · refine ⟨Sum.inl ⟨m, (P.toFinset, Q.toFinset)⟩, ?_, P, m, Q, rfl, hP, hQ, rfl⟩
        rw [Finset.inl_mem_disjSum]
        unfold codesMin
        have hmL := hmem.2.1 m (by simp)
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_powerset]
        refine ⟨by show m < L + 1; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_Ioc]; exact ⟨hP x hx, hmem.2.1 x (by simp [hx])⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_Ioc]; exact ⟨hQ x hx, hmem.2.1 x (by simp [hx])⟩
      · refine ⟨Sum.inr ⟨M, (P.toFinset, Q.toFinset)⟩, ?_, P, M, Q, rfl, hP, hQ, rfl⟩
        rw [Finset.inr_mem_disjSum]
        unfold codesMax
        have hML := hmem.2.1 M (by simp)
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_powerset]
        refine ⟨by show M < L + 1; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_range]; exact hP x hx
        · intro x hx
          rw [List.mem_toFinset] at hx
          rw [Finset.mem_range]; exact hQ x hx
    · intro c _ a ha a' ha'
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨ha1', ha2'⟩ := ha'
      rcases c with c | c
      · exact relMin_subsingleton (nf_of_mem_typicalSeqs ha1) (nf_of_mem_typicalSeqs ha1') ha2 ha2'
      · exact relMax_subsingleton (nf_of_mem_typicalSeqs ha1) (nf_of_mem_typicalSeqs ha1') ha2 ha2'
  rw [Finset.card_disjSum] at hcard
  have h1 := card_codesMin L
  have h2 := card_codesMax L
  have h3 := pow_succ 4 L
  generalize 4 ^ L = t at *
  generalize 4 ^ (L + 1) = s at *
  omega

/-! ### Remark 3.4: the bound of Lemma 3.3 (ii) is sharp

The sequence `… (L-2) 2 (L-1) 1 L 0 L 1 (L-1) 2 (L-2) …` is a normal form of length `2 L + 1`
with maximum `L`.  Position `i ≤ 2 L` has distance `d = |i - L|` from the centre and value
`d / 2` if `d` is even, `L - (d - 1) / 2` if `d` is odd. -/

end Lax689794Proofs.Seq

end

/-! ### `Lax689794Proofs.Chars.CountCard` -/

section

/-!
# Counting characteristics (2): the number of well-formed characteristics

`wf_finite` and `card_wf_le : #{t | Wf B kmax t} ≤ charBound |B| kmax`.

A characteristic is written as a **bracket word** over the alphabet `Tok = Option (label × sequence)`:
`enc (node S y ks) = some (S, y) :: (enc ks ++ [none])`, i.e. a run opens with its data and closes with `none`.
This is a prefix code (`enc_prefix`), so `enc` is injective.  A well-formed characteristic has `≤ M = (2b+2)²` runs
(`Wf.count_le`), hence its word has length `≤ 2M`, over the alphabet `none`, or `some (S, y)` with `S ⊆ B` and `y` a
non-empty typical sequence with entries `≤ kmax`.  There are at most `(2^b · (8/3) 4^kmax + 2)^{2M}` such words, and
`2^b·(8/3)·4^kmax + 2 ≤ 2^{2b + 2kmax + 4}` gives `charBound` (with room to spare).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## lists of bounded length over a finite alphabet -/

/-- All lists of length `≤ n` over the alphabet `A`. -/
def listsLE {α : Type} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((A ×ˢ listsLE A n).image (fun p => p.1 :: p.2))

theorem mem_listsLE {α : Type} [DecidableEq α] {A : Finset α} {n : ℕ} {l : List α} :
    l ∈ listsLE A n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ A := by
  induction n generalizing l with
  | zero =>
    simp only [listsLE, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 (by omega)
  | succ n ih =>
    simp only [listsLE, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro (rfl | ⟨a, t, ⟨ha, ht⟩, rfl⟩)
      · simp
      · obtain ⟨h1, h2⟩ := ih.1 ht
        refine ⟨by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => exact Or.inl rfl
      | cons a t =>
        refine Or.inr ⟨a, t, ⟨h2 a (by simp), ih.2 ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩⟩, rfl⟩

theorem card_listsLE {α : Type} [DecidableEq α] (A : Finset α) (n : ℕ) :
    (listsLE A n).card ≤ (A.card + 1) ^ n := by
  induction n with
  | zero => simp [listsLE]
  | succ n ih =>
    have h1 : (listsLE A (n + 1)).card ≤ ((A ×ˢ listsLE A n).image (fun p => p.1 :: p.2)).card + 1 := by
      exact Finset.card_insert_le ([] : List α) ((A ×ˢ listsLE A n).image (fun p => p.1 :: p.2))
    have h2 := Finset.card_image_le (s := A ×ˢ listsLE A n) (f := fun p : α × List α => p.1 :: p.2)
    rw [Finset.card_product] at h2
    have h3 : A.card * (listsLE A n).card ≤ A.card * (A.card + 1) ^ n := Nat.mul_le_mul_left _ ih
    have h4 : 1 ≤ (A.card + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    have h5 : (A.card + 1) ^ (n + 1) = A.card * (A.card + 1) ^ n + (A.card + 1) ^ n := by ring
    omega

/-! ## bracket words of characteristics -/

/-- Tokens: `some (label, sequence)` opens a run, `none` closes it. -/
abbrev Tok := Option (Finset ℕ × List ℕ)

namespace CT

mutual
/-- The bracket word of a characteristic. -/
def enc : CT → List Tok
  | node S y ks => some (S, y) :: (encL ks ++ [none])
def encL : List CT → List Tok
  | [] => []
  | k :: ks => enc k ++ encL ks
end

theorem encL_length : ∀ {ks : List CT}, (∀ k ∈ ks, (enc k).length = 2 * count k) →
    (encL ks).length = 2 * countL ks
  | [], _ => by simp [encL, countL]
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := encL_length (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    simp only [encL, countL, List.length_append]
    omega

theorem enc_length (t : CT) : (enc t).length = 2 * count t := by
  induction t using ind with
  | h S y ks ih =>
    have := encL_length ih
    simp only [enc, count, List.length_cons, List.length_append, List.length_nil]
    omega

theorem enc_ne_nil_some (t : CT) : ∃ a l, enc t = some a :: l := by
  cases t with
  | node S y ks => exact ⟨(S, y), _, rfl⟩

/-- The forest part of the prefix-code property. -/
theorem encL_prefix : ∀ {ks : List CT},
    (∀ k ∈ ks, ∀ (t' : CT) (R R' : List Tok), enc k ++ R = enc t' ++ R' → k = t' ∧ R = R') →
    ∀ (ks' : List CT) (R R' : List Tok), encL ks ++ none :: R = encL ks' ++ none :: R' → ks = ks' ∧ R = R'
  | [], _, ks', R, R', h => by
    cases ks' with
    | nil => simpa [encL] using h
    | cons k' rest' =>
      obtain ⟨a, l, hk'⟩ := enc_ne_nil_some k'
      simp [encL, hk'] at h
  | k :: ks, hP, ks', R, R', h => by
    cases ks' with
    | nil =>
      obtain ⟨a, l, hk⟩ := enc_ne_nil_some k
      simp [encL, hk] at h
    | cons k' ks'' =>
      have h1 : enc k ++ (encL ks ++ none :: R) = enc k' ++ (encL ks'' ++ none :: R') := by
        simpa [encL, List.append_assoc] using h
      obtain ⟨rfl, h2⟩ := hP k (by simp) k' _ _ h1
      obtain ⟨rfl, rfl⟩ := encL_prefix (fun k'' hk'' => hP k'' (List.mem_cons_of_mem _ hk'')) ks'' R R' h2
      exact ⟨rfl, rfl⟩

/-- `enc` is a prefix code. -/
theorem enc_prefix (t : CT) : ∀ (t' : CT) (R R' : List Tok), enc t ++ R = enc t' ++ R' → t = t' ∧ R = R' := by
  induction t using ind with
  | h S y ks ih =>
    intro t' R R' h
    cases t' with
    | node S' y' ks' =>
      simp only [enc, List.cons_append, List.cons.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      have h' : encL ks ++ none :: R = encL ks' ++ none :: R' := by simpa using h
      obtain ⟨rfl, rfl⟩ := encL_prefix ih ks' R R' h'
      exact ⟨rfl, rfl⟩

theorem enc_injective : Function.Injective enc := by
  intro t t' h
  exact (enc_prefix t t' [] [] (by simpa using h)).1

/-! ## the alphabet -/

/-- The tokens that can occur in a well-formed characteristic over `B` with entries `≤ kmax`. -/
def charAlph (B : Finset ℕ) (kmax : ℕ) : Finset Tok :=
  Finset.insertNone (B.powerset ×ˢ typicalSeqs kmax)

theorem card_charAlph (B : Finset ℕ) (kmax : ℕ) :
    (charAlph B kmax).card = 2 ^ B.card * (typicalSeqs kmax).card + 1 := by
  simp [charAlph, Finset.card_insertNone, Finset.card_product, Finset.card_powerset]

theorem encL_mem {ks : List CT} {a : Tok} : a ∈ encL ks ↔ ∃ k ∈ ks, a ∈ enc k := by
  induction ks with
  | nil => simp [encL]
  | cons k ks ih => simp [encL, ih]

theorem le_foldr_max {e : ℕ} : ∀ {y : List ℕ}, e ∈ y → e ≤ y.foldr max 0
  | [], h => by simp at h
  | a :: y, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max h) (le_max_right _ _)

theorem maxEntry_le_maxEntryL : ∀ {ks : List CT} {k : CT}, k ∈ ks → maxEntry k ≤ maxEntryL ks
  | [], k, h => by simp at h
  | k' :: ks, k, h => by
    simp only [maxEntryL]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (maxEntry_le_maxEntryL h) (le_max_right _ _)

theorem Good.typical_eq {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    typical y = y := by
  unfold Good at h; exact h.2.1

theorem Good.seq_ne_nil {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    y ≠ [] := by
  unfold Good at h; exact h.2.2.1

theorem enc_mem_alph {B : Finset ℕ} {kmax : ℕ} (t : CT) :
    Good B t → maxEntry t ≤ kmax → ∀ a ∈ enc t, a ∈ charAlph B kmax := by
  induction t using ind with
  | h S y ks ih =>
    intro hg hm a ha
    have hm' : max (y.foldr max 0) (maxEntryL ks) ≤ kmax := hm
    simp only [enc, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | (rfl | ha)
    · rw [charAlph, Finset.mem_insertNone]
      intro x hx
      rw [Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [Finset.mem_product, Finset.mem_powerset, mem_typicalSeqs]
      exact ⟨hg.label_sub, hg.seq_ne_nil, fun e he => le_trans (le_foldr_max he) (le_trans (le_max_left _ _) hm'),
        hg.typical_eq⟩
    · obtain ⟨k, hk, hak⟩ := encL_mem.1 ha
      exact ih k hk (hg.kids k hk) (le_trans (maxEntry_le_maxEntryL hk) (le_trans (le_max_right _ _) hm')) a hak
    · rw [charAlph, Finset.mem_insertNone]
      intro x hx
      simp at hx
    · simp at ha

/-! ## the numeric bound -/

theorem card_num (b k s : ℕ) (hs : 3 * s ≤ 8 * 4 ^ k) :
    (2 ^ b * s + 1 + 1) ^ (2 * runBound b) ≤ charBound b k := by
  unfold charBound
  have hX : 2 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by norm_num) b
  have hX1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hY : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hs' : s ≤ 3 * 4 ^ k := by omega
  have hPQ : 2 ^ (2 * b + 2 * k + 4) = 4 ^ b * 4 ^ k * 16 := by
    rw [pow_add, pow_add, pow_mul, pow_mul]; norm_num
  have h1 : 2 ^ b * s + 1 + 1 ≤ 2 ^ (2 * b + 2 * k + 4) := by
    rw [hPQ]
    have h2 : 2 ^ b * s ≤ 4 ^ b * (3 * 4 ^ k) := Nat.mul_le_mul hX hs'
    have h3 : 1 ≤ 4 ^ b * 4 ^ k := Nat.mul_le_mul (le_trans hX1 hX) hY
    nlinarith
  calc (2 ^ b * s + 1 + 1) ^ (2 * runBound b)
      ≤ (2 ^ (2 * b + 2 * k + 4)) ^ (2 * runBound b) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 * b + 2 * k + 4) * (2 * runBound b)) := by rw [← pow_mul]
    _ = 2 ^ (16 * (b + 1) ^ 2 * (b + k + 2)) := by
      congr 1
      unfold runBound
      ring

end CT

/-! ## the theorems -/

open CT in
theorem wf_maps (B : Finset ℕ) (kmax : ℕ) :
    Set.MapsTo enc {t : CT | CT.Wf B kmax t} ↑(listsLE (charAlph B kmax) (2 * runBound B.card)) := by
  intro t ht
  have ht' : CT.Wf B kmax t := ht
  rw [Finset.mem_coe, mem_listsLE, enc_length]
  refine ⟨?_, enc_mem_alph t ht'.good ht'.bounded⟩
  have := ht'.count_le
  omega

open CT in
theorem wf_finite (B : Finset ℕ) (kmax : ℕ) : {t : CT | CT.Wf B kmax t}.Finite :=
  Set.Finite.of_injOn (wf_maps B kmax) enc_injective.injOn (Finset.finite_toSet _)

open CT in
/-- **The counting bound (paper Lemma 4.1 / 5.3 / A–Z §3.6).** -/
theorem card_wf_le (B : Finset ℕ) (kmax : ℕ) : {t : CT | CT.Wf B kmax t}.ncard ≤ charBound B.card kmax := by
  have h1 : {t : CT | CT.Wf B kmax t}.ncard ≤ (↑(listsLE (charAlph B kmax) (2 * runBound B.card)) : Set (List Tok)).ncard :=
    Set.ncard_le_ncard_of_injOn enc (wf_maps B kmax) enc_injective.injOn (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  refine le_trans h1 (le_trans (card_listsLE _ _) ?_)
  rw [card_charAlph]
  exact card_num B.card kmax _ (card_typicalSeqs_le kmax)

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.CountTables` -/

section

/-!
# Counting characteristics (3): table sizes and the closed form of `charBound`

* `charBound_le : charBound (l+1) (k+1) ≤ 2^(720 l³)` for `k < l`, `1 ≤ l` (the exponent is
  `16 (l+2)² (l+k+4) ≤ 16 · 9 l² · 5 l`);
* `tables_length_le`, `tables_length_le_of_width`: every table has at most `charBound (l+1) (k+1)` entries, because it is
  duplicate-free and consists of well-formed characteristics.  The latter fact (`tables_wf`, preservation of `CT.Wf` by
  `forgetC`/`joinC`/`introC`) is proved elsewhere; here it is the explicit hypothesis `TablesWf`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## `charBound` -/

theorem charBound_mono {b b' : ℕ} (k : ℕ) (h : b ≤ b') : charBound b k ≤ charBound b' k := by
  unfold charBound
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : (b + 1) ^ 2 ≤ (b' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : b + k + 2 ≤ b' + k + 2 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2

/-! ## tables -/

theorem tables_nodup (adj : Adj) (k : ℕ) (nt : NT) : (tables adj k nt).Nodup := by
  cases nt <;> simp [tables, forgetTable, introTable, joinTable, List.nodup_dedup]

def TablesWf : Prop :=
  ∀ {adj : Adj} {k : ℕ} {nt : NT}, nt.Good adj → ∀ c ∈ tables adj k nt, CT.Wf nt.bag (k + 1) c

/-- Every table has at most `charBound (ℓ+1) (k+1)` entries (as the lists are duplicate-free). -/
theorem tables_length_le (tables_wf : TablesWf) {adj : Adj} {k l : ℕ} {nt : NT} (hg : nt.Good adj)
    (hb : nt.bag.card ≤ l + 1) :
    (tables adj k nt).length ≤ charBound (l + 1) (k + 1) := by
  have h1 : (tables adj k nt).length = (tables adj k nt).toFinset.card :=
    (List.toFinset_card_of_nodup (tables_nodup adj k nt)).symm
  have h2 : ((tables adj k nt).toFinset : Set CT) ⊆ {t : CT | CT.Wf nt.bag (k + 1) t} := by
    intro c hc
    exact tables_wf hg c (List.mem_toFinset.1 hc)
  have h3 : (tables adj k nt).toFinset.card ≤ {t : CT | CT.Wf nt.bag (k + 1) t}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard h2 (wf_finite _ _)
  exact le_trans (h1 ▸ h3) (le_trans (card_wf_le nt.bag (k + 1)) (charBound_mono (k + 1) hb))

theorem bag_card_le_of_width {nt : NT} {l : ℕ} (hw : nt.toRT.Width l) : nt.bag.card ≤ l + 1 :=
  hw nt.bag (by cases nt <;> simp [NT.toRT, RT.bags, NT.bag])

/-- (blueprint `tables_all_length_le`, with the vacuous hypotheses removed) if a nice tree has width `≤ l`, every
table of it is small. -/
theorem tables_length_le_of_width (tables_wf : TablesWf) {adj : Adj} {k l : ℕ} {nt : NT} (hg : nt.Good adj)
    (hw : nt.toRT.Width l) :
    (tables adj k nt).length ≤ charBound (l + 1) (k + 1) :=
  tables_length_le tables_wf hg (bag_card_le_of_width hw)

end Lax689794Proofs.Chars

end

end SourceModule24

-- Lax689794Proofs.Chars.NormConn
section SourceModule25

/-!
# `Conn` and `norm` (work package C1)

* `Conn_relabel_erase`, `verts_relabel_erase` — forgetting a vertex keeps connectedness;
* `collapse` — a connected run tree all of whose vertices lie in its root label normalises to one leaf run;
* `Conn_norm` — `norm` preserves connectedness;
* `survivors_keys_distinct` — the un-pruned normalised kids of a connected run have pairwise distinct keys
  (this is why the sorting of `norm` is canonical on connected trees).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem ConnL_iff {ks : List CT} : ConnL ks ↔ ∀ k ∈ ks, Conn k := by
  induction ks with
  | nil => simp [ConnL]
  | cons k ks ih => simp [ConnL, ih]

/-- The clauses of `Conn (node S y ks)`. -/
def KidsConn (S : Finset ℕ) (ks : List CT) : Prop :=
  ConnL ks ∧ (∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S)

theorem conn_node {S : Finset ℕ} {y : List ℕ} {ks : List CT} : Conn (node S y ks) ↔ KidsConn S ks := Iff.rfl

/-! ## forgetting a vertex -/

theorem S_relabel (f : Finset ℕ → Finset ℕ) (q : CT) : (relabel f q).S = f q.S := by
  cases q; rfl

mutual
theorem mem_verts_relabel_erase_rec (x : ℕ) : ∀ (q : CT) (v : ℕ),
    v ∈ verts (relabel (fun S => S.erase x) q) ↔ v ≠ x ∧ v ∈ verts q
  | node S y ks, v => by
    rw [relabel_node, mem_verts, mem_verts, Finset.mem_erase, ← mem_vertsL, ← mem_vertsL,
      ← relabelL_eq_map, mem_vertsL_relabelL_rec x ks v]
    tauto
theorem mem_vertsL_relabelL_rec (x : ℕ) : ∀ (ks : List CT) (v : ℕ),
    v ∈ vertsL (relabelL (fun S => S.erase x) ks) ↔ v ≠ x ∧ v ∈ vertsL ks
  | [], v => by simp [relabelL, vertsL]
  | k :: ks, v => by
    rw [relabelL, vertsL, vertsL, Finset.mem_union, Finset.mem_union, mem_verts_relabel_erase_rec x k v,
      mem_vertsL_relabelL_rec x ks v]
    tauto
end

theorem mem_verts_relabel_erase_pair : (type_of% @mem_verts_relabel_erase_rec) ∧ (type_of% @mem_vertsL_relabelL_rec) :=
  ⟨@mem_verts_relabel_erase_rec, @mem_vertsL_relabelL_rec⟩

theorem mem_verts_relabel_erase : type_of% @mem_verts_relabel_erase_rec := mem_verts_relabel_erase_pair.1

theorem verts_relabel_erase (x : ℕ) (q : CT) :
    verts (relabel (fun S => S.erase x) q) = (verts q).erase x := by
  ext v; rw [mem_verts_relabel_erase, Finset.mem_erase]

mutual
theorem conn_relabel_erase_rec (x : ℕ) : ∀ q : CT, Conn q → Conn (relabel (fun S => S.erase x) q)
  | node S y ks, h => by
    have hL := connL_relabelL_erase_rec x ks h.1
    rw [relabel_node, conn_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [← relabelL_eq_map]; exact hL
    · intro k' hk' v hv hvk
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      rw [S_relabel, Finset.mem_erase]
      rw [Finset.mem_erase] at hv
      rw [mem_verts_relabel_erase] at hvk
      exact ⟨hv.1, h.2.1 k hk v hv.2 hvk.2⟩
    · rw [List.pairwise_map]
      refine h.2.2.imp ?_
      intro a b hab v hva hvb
      rw [mem_verts_relabel_erase] at hva hvb
      rw [Finset.mem_erase]
      exact ⟨hva.1, hab v hva.2 hvb.2⟩
theorem connL_relabelL_erase_rec (x : ℕ) : ∀ ks : List CT, ConnL ks → ConnL (relabelL (fun S => S.erase x) ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_relabel_erase_rec x k h.1, connL_relabelL_erase_rec x ks h.2⟩
end

theorem conn_relabel_erase_pair : (type_of% @conn_relabel_erase_rec) ∧ (type_of% @connL_relabelL_erase_rec) :=
  ⟨@conn_relabel_erase_rec, @connL_relabelL_erase_rec⟩

theorem conn_relabel_erase : type_of% @conn_relabel_erase_rec := conn_relabel_erase_pair.1

/-! ## collapse -/

mutual
/-- A connected run tree whose vertices all lie in its root label normalises to a single leaf run. -/
theorem norm_collapse : ∀ q : CT, Conn q → verts q ⊆ q.S → norm q = node q.S (q.y.take 1) []
  | node S y ks, h, hv => by
    rw [norm_node']
    have hk : ((ks.map norm).filter (keep S)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro n hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
      have hvk : verts k ⊆ k.S := fun v hvv =>
        h.2.1 k hk v (hv (verts_le_of_kid (q := node S y ks) hk hvv)) hvv
      have h1 : (norm k).kids = [] := by rw [norm_collapseL ks h.1 k hk hvk]; rfl
      have h2 : (norm k).S ⊆ S := by
        rw [S_norm]
        exact (S_le_verts k).trans ((verts_le_of_kid (q := node S y ks) hk).trans hv)
      intro hkeep
      exact (keep_eq_true_iff.1 hkeep) ⟨h1, h2⟩
    rw [hk]; rfl
theorem norm_collapseL : ∀ ks : List CT, ConnL ks → ∀ k ∈ ks, verts k ⊆ k.S → norm k = node k.S (k.y.take 1) []
  | [], _, k, hk, _ => by simp at hk
  | k' :: ks, h, k, hk, hv => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e] at hv ⊢; exact norm_collapse k' h.1 hv
    · exact norm_collapseL ks h.2 k hk hv
end

theorem collapseL {ks : List CT} (h : ConnL ks) {k : CT} (hk : k ∈ ks) (hv : verts k ⊆ k.S) :
    (norm k).kids = [] := by
  rw [norm_collapseL ks h k hk hv]; rfl

/-! ## survivors have distinct keys -/

theorem key_norm (S : Finset ℕ) (k : CT) : key S (norm k) = key S k := by
  simp [key, verts_norm]

/-- A kid of a connected run that survives the pruning owns a vertex. -/
theorem owns_of_keep {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) {k : CT} (hk : k ∈ ks)
    (hkeep : keep S (norm k) = true) : (verts k \ S).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
  have hvk : verts k ⊆ k.S := fun v hv => h.2.1 k hk v (hne hv) hv
  have h1 := collapseL h.1 hk hvk
  have h2 : (norm k).S ⊆ S := by
    rw [S_norm]; exact (S_le_verts k).trans hne
  exact (keep_eq_true_iff.1 hkeep) ⟨h1, h2⟩

theorem survivors_keys_distinct {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) :
    ((ks.map norm).filter (keep S)).Pairwise (fun a b => key S a ≠ key S b) := by
  rw [List.pairwise_filter, List.pairwise_map]
  refine h.2.2.imp_of_mem ?_
  intro a b ha hb hab hka hkb hkey
  rw [key_norm, key_norm] at hkey
  have hne := owns_of_keep h ha hka
  obtain ⟨u, hu⟩ := Finset.min_of_nonempty hne
  have hu' : u ∈ verts a \ S := Finset.mem_of_min hu
  have hu'' : u ∈ verts b \ S := Finset.mem_of_min (by unfold key at hkey; rw [← hkey]; exact hu)
  exact (Finset.mem_sdiff.1 hu').2 (hab u (Finset.mem_sdiff.1 hu').1 (Finset.mem_sdiff.1 hu'').1)

/-- Sorting a list with pairwise distinct keys gives strictly increasing keys. -/
theorem sortKids_strict {S : Finset ℕ} {F : List CT} (h : F.Pairwise (fun a b => key S a ≠ key S b)) :
    (sortKids S F).Pairwise (fun a b => key S a < key S b) := by
  have h1 : (sortKids S F).Pairwise (fun a b => key S a ≠ key S b) :=
    ((sortKids_perm S F).pairwise_iff (fun {x y} hxy => Ne.symm hxy)).2 h
  have h2 := sortKids_pairwise S F
  have := h1.and h2
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne b a)

/-! ## `norm` preserves `Conn` -/

theorem kidsConn_map_norm {S : Finset ℕ} {ks : List CT} (h : KidsConn S ks) :
    (∀ n ∈ ks.map norm, ∀ v ∈ S, v ∈ verts n → v ∈ n.S) ∧
    (ks.map norm).Pairwise (fun a b => ∀ v, v ∈ verts a → v ∈ verts b → v ∈ S) := by
  refine ⟨?_, ?_⟩
  · intro n hn v hv hvn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    rw [verts_norm] at hvn; rw [S_norm]; exact h.2.1 k hk v hv hvn
  · rw [List.pairwise_map]
    refine h.2.2.imp ?_
    intro a b hab v hva hvb
    rw [verts_norm] at hva hvb; exact hab v hva hvb

theorem conn_normF {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : KidsConn S ks)
    (hn : ConnL (ks.map norm)) : Conn (normF S y ((ks.map norm).filter (keep S))) := by
  obtain ⟨h2, h3⟩ := kidsConn_map_norm h
  have hcn := ConnL_iff.1 hn
  have hsub : ∀ n ∈ (ks.map norm).filter (keep S), n ∈ ks.map norm := fun n hn => (List.mem_filter.1 hn).1
  have h3' : ((ks.map norm).filter (keep S)).Pairwise
      (fun a b => ∀ v, v ∈ verts a → v ∈ verts b → v ∈ S) := h3.sublist (List.filter_sublist)
  generalize (ks.map norm).filter (keep S) = F at hsub h3'
  match F, hsub, h3' with
  | [], _, _ => simp only [normF_nil, conn_node, KidsConn]; exact ⟨trivial, by simp, by simp⟩
  | [k], hsub, _ =>
    rw [normF_single]
    have hk := hsub k (by simp)
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      have hc := hcn _ hk
      simp only [CT.S] at hS; subst hS
      exact hc
    · simp only [conn_node, KidsConn]
      refine ⟨⟨hcn k hk, trivial⟩, ?_, by simp⟩
      intro k' hk'
      simp at hk'; subst hk'; exact h2 k' hk
  | a :: b :: t, hsub, h3' =>
    rw [normF_ge2, conn_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [ConnL_iff]; intro k hk; rw [mem_sortKids] at hk; exact hcn k (hsub k hk)
    · intro k hk; rw [mem_sortKids] at hk; exact h2 k (hsub k hk)
    · exact ((sortKids_perm S _).pairwise_iff (fun {x y} hxy v hvy hvx => hxy v hvx hvy)).2 h3'

mutual
theorem conn_norm_rec : ∀ q : CT, Conn q → Conn (norm q)
  | node S y ks, h => by
    rw [norm_node']
    apply conn_normF h
    rw [← normL_eq_map]
    exact connL_normL_rec ks h.1
theorem connL_normL_rec : ∀ ks : List CT, ConnL ks → ConnL (normL ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_norm_rec k h.1, connL_normL_rec ks h.2⟩
end

theorem conn_norm_pair : (type_of% @conn_norm_rec) ∧ (type_of% @connL_normL_rec) :=
  ⟨@conn_norm_rec, @connL_normL_rec⟩

theorem conn_norm : type_of% @conn_norm_rec := conn_norm_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule25

-- Lax689794Proofs.Chars.NormConfl
section SourceModule26

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## sequence facts -/

theorem head_push (t : List ℕ) (x y : ℕ) : (push (x :: t) y).head? = some x := by
  unfold push cut
  by_cases h : ∀ z ∈ t, InR z x y
  · rw [if_pos h]
    by_cases h2 : t = [] ∧ x = y
    · rw [if_pos h2]; simp [h2.2]
    · rw [if_neg h2]; simp
  · rw [if_neg h]; simp

theorem head_foldl_push (z : List ℕ) : ∀ (t : List ℕ) (x : ℕ), t.head? = some x → (z.foldl push t).head? = some x := by
  induction z with
  | nil => intro t x h; exact h
  | cons a z ih =>
    intro t x h
    cases t with
    | nil => simp at h
    | cons x' t' =>
      simp only [List.head?_cons, Option.some.injEq] at h; subst h
      exact ih _ _ (head_push t' x' a)

theorem head_typical_cons (a : ℕ) (l : List ℕ) : (typical (a :: l)).head? = some a := by
  have : typical (a :: l) = l.foldl push [a] := by
    simp [typical, push_nil]
  rw [this]
  exact head_foldl_push l [a] a rfl

theorem take_one_of_head {l : List ℕ} {a : ℕ} (h : l.head? = some a) : l.take 1 = [a] := by
  cases l with
  | nil => simp at h
  | cons b l => simp at h; simp [h]

/-- The first entry of a concatenation's typical sequence is the first entry of the first part. -/
theorem typical_append_take_one {y : List ℕ} (hy : y ≠ []) (z : List ℕ) :
    (typical (y ++ z)).take 1 = y.take 1 := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l =>
    rw [List.cons_append, take_one_of_head (head_typical_cons a (l ++ z))]
    simp

/-! ## non-empty sequences -/

mutual
/-- All run sequences are non-empty. -/
def YNe : CT → Prop
  | node S y ks => y ≠ [] ∧ YNeL ks
def YNeL : List CT → Prop
  | [] => True
  | k :: ks => YNe k ∧ YNeL ks
end

/-! ## the relabelling -/

/-- Forget the vertex `x` from every label. -/
abbrev rl (x : ℕ) : CT → CT := relabel (fun S => S.erase x)

theorem rl_node (x : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    rl x (node S y ks) = node (S.erase x) y (ks.map (rl x)) := relabel_node _ _ _ _

/-- `norm ∘ rl x`. -/
def g (x : ℕ) (n : CT) : CT := norm (rl x n)

theorem norm_rl_node (x : ℕ) (S : Finset ℕ) (y : List ℕ) (F : List CT) :
    norm (rl x (node S y F)) = normF (S.erase x) y ((F.map (g x)).filter (keep (S.erase x))) := by
  rw [rl_node, norm_node', List.map_map]; rfl

/-- A pruned kid stays pruned. -/
theorem keep_g_false (x : ℕ) {S : Finset ℕ} {n : CT} (h : keep S n = false) :
    keep (S.erase x) (g x n) = false := by
  obtain ⟨h1, h2⟩ := keep_eq_false_iff.1 h
  obtain ⟨Sn, yn, kn⟩ := n
  simp only [CT.kids, CT.S] at h1 h2; subst h1
  unfold g
  rw [rl_node, norm_node']
  simp only [List.map_nil, List.filter_nil, normF_nil]
  rw [keep_eq_false_iff]
  exact ⟨rfl, Finset.erase_subset_erase x h2⟩

theorem filter_g (x : ℕ) (S : Finset ℕ) (K : List CT) :
    (K.map (g x)).filter (keep (S.erase x)) = ((K.filter (keep S)).map (g x)).filter (keep (S.erase x)) := by
  induction K with
  | nil => rfl
  | cons n K ih =>
    by_cases hn : keep S n = true
    · simp [List.filter_cons, hn, ih]
    · have hn' : keep S n = false := by simpa using hn
      have := keep_g_false x hn'
      simp [List.filter_cons, hn', this, ih]

/-- A permutation of the (filtered) kids with distinct keys does not change the normal form. -/
theorem normF_perm {S : Finset ℕ} {y : List ℕ} {L1 L2 : List CT} (hp : L1.Perm L2)
    (hd : L2.Pairwise (fun a b => key S a ≠ key S b)) : normF S y L1 = normF S y L2 := by
  match L1, L2, hp, hd with
  | [], [], _, _ => rfl
  | [], _ :: _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _ => exact absurd hp.length_eq (by simp)
  | [a], [b], hp, _ =>
    have : a = b := by simpa using hp.eq_singleton
    subst this; rfl
  | [a], _ :: _ :: _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _ :: _, [b], hp, _ => exact absurd hp.length_eq (by simp)
  | a :: b :: t, c :: d :: u, hp, hd =>
    rw [normF_ge2, normF_ge2]
    congr 1
    haveI : Std.Symm (fun a b : CT => key S a ≠ key S b) := ⟨fun a b h => Ne.symm h⟩
    apply List.Perm.eq_of_pairwise (le := fun a b => key S a ≤ key S b)
    · intro a b ha hb h1 h2
      have ha' : a ∈ c :: d :: u := (sortKids_perm S _).mem_iff.1 ha |> hp.mem_iff.1
      have hb' : b ∈ c :: d :: u := (sortKids_perm S _).mem_iff.1 hb
      by_contra hne
      exact hd.forall ha' hb' hne (le_antisymm h1 h2)
    · exact sortKids_pairwise _ _
    · exact sortKids_pairwise _ _
    · exact ((sortKids_perm S _).trans hp).trans (sortKids_perm S _).symm

theorem g_node (x : ℕ) (S : Finset ℕ) (y : List ℕ) (F : List CT) :
    g x (node S y F) = normF (S.erase x) y ((F.map (g x)).filter (keep (S.erase x))) := norm_rl_node x S y F

theorem keep_normF_nil (S : Finset ℕ) (y : List ℕ) : keep S (normF S y []) = false := by
  rw [keep_eq_false_iff]; exact ⟨rfl, subset_rfl⟩

theorem keep_normF_ne {S : Finset ℕ} {y : List ℕ} {N : List CT} (hN : N ≠ []) (hk : ∀ n ∈ N, keep S n = true) :
    keep S (normF S y N) = true := by
  rw [keep_eq_true_iff]
  match N, hN, hk with
  | [k'], _, hk =>
    rw [normF_single]
    have hk' := keep_eq_true_iff.1 (hk k' (by simp))
    split_ifs with hS
    · intro ⟨h1, h2⟩
      exact hk' ⟨h1, by rw [hS]⟩
    · intro ⟨h1, _⟩; exact absurd h1 (by simp [CT.kids])
  | a :: b :: t, _, hk =>
    rw [normF_ge2]
    intro ⟨h1, _⟩
    exact sortKids_ne_nil (by simp) h1

theorem take_take_one (y : List ℕ) : (y.take 1).take 1 = y.take 1 := by simp [List.take_take]

theorem typ_assoc_l (a b c : List ℕ) : typical (typical (a ++ b) ++ c) = typical (a ++ b ++ c) :=
  (typical_append_typical_left (a ++ b) c).symm

theorem typ_assoc_r (a b c : List ℕ) : typical (a ++ typical (b ++ c)) = typical (a ++ (b ++ c)) :=
  (typical_append_typical_right a (b ++ c)).symm

/-- The one-step invariance, at a node. -/
theorem nrn_step (x : ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) (hy : y ≠ [])
    (hd : ((ks.map (g x)).filter (keep (S.erase x))).Pairwise
      (fun a b => key (S.erase x) a ≠ key (S.erase x) b))
    (IH : ∀ k ∈ ks, g x (norm k) = g x k) :
    norm (rl x (norm (node S y ks))) = norm (rl x (node S y ks)) := by
  have hK : ks.map (g x) = (ks.map norm).map (g x) := by
    rw [List.map_map]; apply List.map_congr_left; intro k hk; exact (IH k hk).symm
  rw [hK, filter_g x S (ks.map norm)] at hd
  rw [norm_node', norm_rl_node, hK, filter_g x S (ks.map norm)]
  generalize (ks.map norm).filter (keep S) = F0 at hd ⊢
  match F0, hd with
  | [], _ =>
    simp [normF_nil, norm_rl_node, take_take_one]
  | [k], _ =>
    obtain ⟨Sk, yk, kk⟩ := k
    rw [normF_single]
    by_cases hS : (node Sk yk kk).S = S
    · rw [if_pos hS]
      simp only [CT.S] at hS; subst hS
      simp only [CT.kids, CT.y]
      rw [norm_rl_node]
      simp only [List.map_cons, List.map_nil]
      rw [g_node]
      generalize hN : (kk.map (g x)).filter (keep (Sk.erase x)) = N
      have hkeep : ∀ n ∈ N, keep (Sk.erase x) n = true := by
        intro n hn; rw [← hN] at hn; exact (List.mem_filter.1 hn).2
      match N, hN, hkeep with
      | [], hN, _ =>
        rw [List.filter_cons_of_neg (by rw [keep_normF_nil]; simp), List.filter_nil, normF_nil, normF_nil,
          typical_append_take_one hy]
      | [k'], hN, hkeep =>
        have hM : keep (Sk.erase x) (normF (Sk.erase x) yk [k']) = true :=
          keep_normF_ne (by simp) hkeep
        rw [List.filter_cons_of_pos hM, List.filter_nil, normF_single (Sk.erase x) y, normF_S, if_pos rfl,
          normF_single (Sk.erase x) yk k', normF_single (Sk.erase x) _ k']
        by_cases hk' : k'.S = Sk.erase x
        · simp only [if_pos hk', CT.y, CT.kids]
          rw [typ_assoc_l, typ_assoc_r, List.append_assoc]
        · simp only [if_neg hk', CT.y, CT.kids]
      | a :: b :: t, hN, hkeep =>
        have hM : keep (Sk.erase x) (normF (Sk.erase x) yk (a :: b :: t)) = true :=
          keep_normF_ne (by simp) hkeep
        rw [List.filter_cons_of_pos hM, List.filter_nil, normF_single (Sk.erase x) y, normF_S, if_pos rfl,
          normF_ge2, normF_ge2]
        rfl
    · rw [if_neg hS, norm_rl_node]
  | a :: b :: t, hd =>
    rw [normF_ge2, norm_rl_node]
    apply normF_perm _ hd
    exact ((List.Perm.map _ (sortKids_perm S _)).filter _)

mutual
theorem g_norm_rec (x : ℕ) : ∀ q : CT, Conn q → YNe q → g x (norm q) = g x q
  | node S y ks, hc, hy => by
    have IH := g_normL_rec x ks hc.1 hy.2
    have hk : KidsConn (S.erase x) (ks.map (rl x)) := by
      have := conn_relabel_erase x _ hc
      rw [relabel_node, conn_node] at this
      exact this
    have hd : ((ks.map (g x)).filter (keep (S.erase x))).Pairwise
        (fun a b => key (S.erase x) a ≠ key (S.erase x) b) := by
      have := survivors_keys_distinct hk
      rw [List.map_map] at this
      exact this
    exact nrn_step x S y ks hy.1 hd IH
theorem g_normL_rec (x : ℕ) : ∀ ks : List CT, ConnL ks → YNeL ks → ∀ k ∈ ks, g x (norm k) = g x k
  | [], _, _, k, hk => by simp at hk
  | k' :: ks, hc, hy, k, hk => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e]; exact g_norm_rec x k' hc.1 hy.1
    · exact g_normL_rec x ks hc.2 hy.2 k hk
end

theorem g_norm_pair : (type_of% @g_norm_rec) ∧ (type_of% @g_normL_rec) :=
  ⟨@g_norm_rec, @g_normL_rec⟩

theorem g_norm : type_of% @g_norm_rec := g_norm_pair.1

/-- **Confluence of the normal form** under forgetting a vertex (repaired statement: `f = erase x`, `p` connected with
non-empty sequences; see the module docstring). -/
theorem norm_relabel_norm (x : ℕ) {p : CT} (hc : Conn p) (hy : YNe p) :
    norm (relabel (fun S => S.erase x) (norm p)) = norm (relabel (fun S => S.erase x) p) :=
  g_norm x p hc hy

end CT

end Lax689794Proofs.Chars

end SourceModule26

-- Lax689794Proofs.Chars.NormMono
section SourceModule27

/-!
# `norm` and `relabel` are monotone for `DomC` (work package C1)

`norm_mono : DomC a b → DomC (norm a) (norm b)` — the pruning and the sorting depend on the labels (shared by
`DomC`-related trees), and the sequences are only concatenated, cut to their first entry and made typical
(Lemmas 3.19 and 3.11).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## sequence facts -/

theorem dom_take_one {a b : List ℕ} (h : Dom a b) : Dom (a.take 1) (b.take 1) := by
  obtain ⟨a', b', ha, hb, hle⟩ := h
  cases a with
  | nil =>
    rw [ext_nil_iff] at ha; subst ha
    have : b' = [] := by simpa using hle
    subst this
    rw [ext_nil_right] at hb; subst hb
    exact Dom.refl _
  | cons x a0 =>
    cases b with
    | nil =>
      rw [ext_nil_iff] at hb; subst hb
      have : a' = [] := by simpa using hle
      subst this; exact absurd ha (by simp)
    | cons z b0 =>
      obtain ⟨p, u, rfl, -⟩ := ext_cons_iff.1 ha
      obtain ⟨q, v, rfl, -⟩ := ext_cons_iff.1 hb
      simp only [List.replicate_succ, List.cons_append] at hle
      cases hle with
      | cons hxz _ =>
        exact ⟨[x], [z], by simpa using Ext.refl [x], by simpa using Ext.refl [z],
          List.Forall₂.cons hxz List.Forall₂.nil⟩

namespace CT

/-! ## `DomCL` as `Forall₂` -/

theorem domCL_iff {a b : List CT} : DomCL a b ↔ List.Forall₂ DomC a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [DomCL]
  | cons k ks ih =>
    cases b with
    | nil => simp [DomCL]
    | cons k' ks' => simp [DomCL, ih]

mutual
theorem domC_verts_rec : ∀ {a b : CT}, DomC a b → verts a = verts b
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, -, hk⟩ := h
    simp only [verts_node]; rw [domCL_vertsL_rec hk]
theorem domCL_vertsL_rec : ∀ {a b : List CT}, DomCL a b → vertsL a = vertsL b
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [vertsL]; rw [domC_verts_rec h.1, domCL_vertsL_rec h.2]
end

theorem domC_verts_pair : (type_of% @domC_verts_rec) ∧ (type_of% @domCL_vertsL_rec) :=
  ⟨@domC_verts_rec, @domCL_vertsL_rec⟩

theorem domC_verts : type_of% @domC_verts_rec := domC_verts_pair.1

theorem domC_S {a b : CT} (h : DomC a b) : a.S = b.S := by
  cases a; cases b; exact h.1

theorem domC_kids_nil {a b : CT} (h : DomC a b) : a.kids = [] ↔ b.kids = [] := by
  cases a with
  | node S y ks =>
    cases b with
    | node S' y' ks' =>
      have hk := domCL_iff.1 h.2.2
      simp only [CT.kids]
      exact ⟨fun e => by subst e; simpa using hk, fun e => by subst e; simpa using hk.length_eq⟩

theorem domC_keep (S : Finset ℕ) {a b : CT} (h : DomC a b) : keep S a = keep S b := by
  have h1 := domC_S h
  have h2 := domC_kids_nil h
  unfold keep isLeaf
  have : (a.kids.isEmpty) = (b.kids.isEmpty) := by
    rw [Bool.eq_iff_iff]; simp [h2]
  rw [this, h1]

theorem domC_key (S : Finset ℕ) {a b : CT} (h : DomC a b) : key S a = key S b := by
  unfold key; rw [domC_verts h]

theorem domCL_filter (S : Finset ℕ) {K K' : List CT} (h : DomCL K K') :
    DomCL (K.filter (keep S)) (K'.filter (keep S)) := by
  rw [domCL_iff] at h ⊢
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l l' hab _ ih =>
    rw [List.filter_cons, List.filter_cons, domC_keep S hab]
    split_ifs
    · exact List.Forall₂.cons hab ih
    · exact ih

theorem domCL_sortKids (S : Finset ℕ) {F F' : List CT} (h : DomCL F F') :
    DomCL (sortKids S F) (sortKids S F') := by
  rw [domCL_iff] at h ⊢
  set l := F.zip F' with hl
  have hF : F = l.map Prod.fst := by
    rw [hl, List.map_fst_zip h.length_eq.le]
  have hF' : F' = l.map Prod.snd := by
    rw [hl, List.map_snd_zip h.length_eq.ge]
  have hmem : ∀ p ∈ l, DomC p.1 p.2 := by
    intro ⟨a, b⟩ hp
    rw [hl] at hp
    exact (List.forall₂_iff_zip.1 h).2 hp
  set r : CT × CT → CT × CT → Bool := fun p q => decide (key S p.1 ≤ key S q.1) with hr
  have h1 : (l.mergeSort r).map Prod.fst = sortKids S F := by
    rw [hF]; unfold sortKids
    exact List.map_mergeSort (fun a _ b _ => rfl)
  have h2 : (l.mergeSort r).map Prod.snd = sortKids S F' := by
    rw [hF']; unfold sortKids
    apply List.map_mergeSort
    intro a ha b hb
    simp only [hr]
    rw [domC_key S (hmem a ha), domC_key S (hmem b hb)]
  rw [← h1, ← h2, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro p hp
  exact hmem p ((List.mem_mergeSort).1 hp)

theorem normF_mono {S : Finset ℕ} {y y' : List ℕ} (hy : Dom y y') :
    ∀ {F F' : List CT}, DomCL F F' → DomC (normF S y F) (normF S y' F')
  | [], [], _ => ⟨rfl, dom_take_one hy, trivial⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | [k], [k'], h => by
    rw [normF_single, normF_single]
    have hS := domC_S h.1
    by_cases hk : k.S = S
    · rw [if_pos hk, if_pos (hS ▸ hk)]
      cases k; cases k'
      obtain ⟨-, hyk, hkids⟩ := h.1
      exact ⟨rfl, dom_typical_iff.1 (Dom.append hy hyk), hkids⟩
    · rw [if_neg hk, if_neg (hS ▸ hk)]
      exact ⟨rfl, hy, h.1, trivial⟩
  | [k], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [k'], h => h.2.elim
  | a :: b :: t, a' :: b' :: t', h => by
    rw [normF_ge2, normF_ge2]
    exact ⟨rfl, hy, domCL_sortKids S h⟩

mutual
theorem norm_mono_rec : ∀ {a b : CT}, DomC a b → DomC (norm a) (norm b)
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    rw [norm_node', norm_node']
    apply normF_mono hy
    apply domCL_filter
    have := normL_mono_rec hk
    rwa [normL_eq_map, normL_eq_map] at this
theorem normL_mono_rec : ∀ {a b : List CT}, DomCL a b → DomCL (normL a) (normL b)
  | [], [], _ => trivial
  | k :: ks, k' :: ks', h => ⟨norm_mono_rec h.1, normL_mono_rec h.2⟩
end

theorem norm_mono_pair : (type_of% @norm_mono_rec) ∧ (type_of% @normL_mono_rec) :=
  ⟨@norm_mono_rec, @normL_mono_rec⟩

theorem norm_mono : type_of% @norm_mono_rec := norm_mono_pair.1

mutual
theorem relabel_mono_rec (f : Finset ℕ → Finset ℕ) : ∀ {a b : CT}, DomC a b → DomC (relabel f a) (relabel f b)
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    exact ⟨rfl, hy, relabelL_mono_rec f hk⟩
theorem relabelL_mono_rec (f : Finset ℕ → Finset ℕ) : ∀ {a b : List CT}, DomCL a b → DomCL (relabelL f a) (relabelL f b)
  | [], [], _ => trivial
  | k :: ks, k' :: ks', h => ⟨relabel_mono_rec f h.1, relabelL_mono_rec f h.2⟩
end

theorem relabel_mono_pair : (type_of% @relabel_mono_rec) ∧ (type_of% @relabelL_mono_rec) :=
  ⟨@relabel_mono_rec, @relabelL_mono_rec⟩

theorem relabel_mono : type_of% @relabel_mono_rec := relabel_mono_pair.1

/-- **`forgetC` is monotone** for `DomC`. -/
theorem forgetC_mono (x : ℕ) {a b : CT} (h : DomC a b) : DomC (forgetC x a) (forgetC x b) :=
  norm_mono (relabel_mono _ h)

end CT

end Lax689794Proofs.Chars

end SourceModule27

-- Lax689794Proofs.Chars.NormGood
section SourceModule28

/-!
# `norm` produces well-formed characteristics (work package C1)

`good_norm : Loc B q → Conn q → Good B (norm q)` — `Loc` is the local part of `Good` that survives relabelling
(labels in `B`, typical non-empty sequences at least `|S|`); the remaining clauses of `Good` (no prunable leaf kid,
single kids change label, strict key order, leaf runs have one entry) are *produced* by `norm`.
`maxEntry_norm_le : maxEntry (norm q) ≤ maxEntry q`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

theorem GoodL_iff {B : Finset ℕ} {ks : List CT} : GoodL B ks ↔ ∀ k ∈ ks, Good B k := by
  induction ks with
  | nil => simp [GoodL]
  | cons k ks ih => simp [GoodL, ih]

mutual
theorem loc_of_good_rec {B : Finset ℕ} : ∀ q : CT, Good B q → Loc B q
  | node S y ks, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, locL_of_goodL_rec ks h.2.2.2.2.2.2.2.2⟩
theorem locL_of_goodL_rec {B : Finset ℕ} : ∀ ks : List CT, GoodL B ks → LocL B ks
  | [], _ => trivial
  | k :: ks, h => ⟨loc_of_good_rec k h.1, locL_of_goodL_rec ks h.2⟩
end

theorem loc_of_good_pair : (type_of% @loc_of_good_rec) ∧ (type_of% @locL_of_goodL_rec) :=
  ⟨@loc_of_good_rec, @locL_of_goodL_rec⟩

theorem loc_of_good : type_of% @loc_of_good_rec := loc_of_good_pair.1

mutual
theorem loc_relabel_erase_rec {B : Finset ℕ} (x : ℕ) : ∀ q : CT, Loc B q → Loc (B.erase x) (relabel (fun S => S.erase x) q)
  | node S y ks, h => by
    refine ⟨Finset.erase_subset_erase x h.1, h.2.1, h.2.2.1, fun e he => ?_, ?_⟩
    · exact (Finset.card_erase_le).trans (h.2.2.2.1 e he)
    · exact locL_relabel_erase_rec x ks h.2.2.2.2
theorem locL_relabel_erase_rec {B : Finset ℕ} (x : ℕ) : ∀ ks : List CT, LocL B ks →
    LocL (B.erase x) (relabelL (fun S => S.erase x) ks)
  | [], _ => trivial
  | k :: ks, h => ⟨loc_relabel_erase_rec x k h.1, locL_relabel_erase_rec x ks h.2⟩
end

theorem loc_relabel_erase_pair : (type_of% @loc_relabel_erase_rec) ∧ (type_of% @locL_relabel_erase_rec) :=
  ⟨@loc_relabel_erase_rec, @locL_relabel_erase_rec⟩

theorem loc_relabel_erase : type_of% @loc_relabel_erase_rec := loc_relabel_erase_pair.1

/-- The cut-down sequence of a run is typical. -/
theorem typical_take_one {y : List ℕ} (hy : y ≠ []) : typical (y.take 1) = y.take 1 := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l => simpa using typical_singleton a

theorem good_normF {B S : Finset ℕ} {y : List ℕ} {F : List CT} (hS : S ⊆ B) (hyt : typical y = y) (hyne : y ≠ [])
    (hge : ∀ e ∈ y, S.card ≤ e) (hF : ∀ n ∈ F, Good B n ∧ ¬ (n.kids = [] ∧ n.S ⊆ S))
    (hd : F.Pairwise (fun a b => key S a ≠ key S b)) : Good B (normF S y F) := by
  match F, hF, hd with
  | [], _, _ =>
    rw [normF_nil]
    refine ⟨hS, typical_take_one hyne, ?_, ?_, fun _ => ?_, by simp, by simp, by simp, trivial⟩
    · cases y with
      | nil => exact absurd rfl hyne
      | cons a l => simp
    · intro e he; exact hge e (List.mem_of_mem_take he)
    · cases y with
      | nil => exact absurd rfl hyne
      | cons a l => simp
  | [k], hF, _ =>
    rw [normF_single]
    obtain ⟨hk, hkp⟩ := hF k (by simp)
    split_ifs with hkS
    · obtain ⟨Sk, yk, kk⟩ := k
      simp only [CT.S] at hkS; subst hkS
      simp only [Good] at hk
      obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9⟩ := hk
      simp only [CT.kids] at hkp
      have hkk : kk ≠ [] := fun e => hkp ⟨e, subset_rfl⟩
      refine ⟨hS, typical_typical _, typical_ne_nil (by simp [hyne]), ?_, fun e => absurd e hkk, hk6, hk7, hk8, hk9⟩
      intro e he
      rcases List.mem_append.1 (mem_of_mem_typical he) with h | h
      · exact hge e h
      · exact hk4 e h
    · refine ⟨hS, hyt, hyne, hge, fun e => by simp at e, ?_, ?_, by simp, ⟨hk, trivial⟩⟩
      · intro j hj hjk; simp at hj; subst hj; exact fun h => hkp ⟨hjk, h⟩
      · intro j hj; have : k = j := by simpa using hj
        subst this; exact hkS
  | a :: b :: t, hF, hd =>
    rw [normF_ge2]
    have hne : sortKids S (a :: b :: t) ≠ [] := sortKids_ne_nil (by simp)
    refine ⟨hS, hyt, hyne, hge, fun e => absurd e hne, ?_, ?_, sortKids_strict hd, ?_⟩
    · intro k hk hkk; rw [mem_sortKids] at hk; exact fun h => (hF k hk).2 ⟨hkk, h⟩
    · intro k hk; have := length_sortKids S (a :: b :: t); rw [hk] at this; simp at this
    · rw [GoodL_iff]; intro k hk; rw [mem_sortKids] at hk; exact (hF k hk).1

mutual
theorem good_norm_rec {B : Finset ℕ} : ∀ q : CT, Loc B q → Conn q → Good B (norm q)
  | node S y ks, h, hc => by
    rw [norm_node']
    apply good_normF h.1 h.2.1 h.2.2.1 h.2.2.2.1
    · intro n hn
      obtain ⟨hn1, hn2⟩ := List.mem_filter.1 hn
      refine ⟨?_, keep_eq_true_iff.1 hn2⟩
      have := goodL_normL_rec ks h.2.2.2.2 hc.1
      rw [normL_eq_map, GoodL_iff] at this
      exact this n hn1
    · exact survivors_keys_distinct hc
theorem goodL_normL_rec {B : Finset ℕ} : ∀ ks : List CT, LocL B ks → ConnL ks → GoodL B (normL ks)
  | [], _, _ => trivial
  | k :: ks, h, hc => ⟨good_norm_rec k h.1 hc.1, goodL_normL_rec ks h.2 hc.2⟩
end

theorem good_norm_pair : (type_of% @good_norm_rec) ∧ (type_of% @goodL_normL_rec) :=
  ⟨@good_norm_rec, @goodL_normL_rec⟩

theorem good_norm : type_of% @good_norm_rec := good_norm_pair.1

/-! ## the largest entry -/

theorem foldr_max_le_iff {l : List ℕ} {n : ℕ} : l.foldr max 0 ≤ n ↔ ∀ e ∈ l, e ≤ n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem maxEntryL_le_iff {ks : List CT} {n : ℕ} :
    maxEntryL ks ≤ n ↔ ∀ k ∈ ks, maxEntry k ≤ n := by
  induction ks with
  | nil => simp [maxEntryL]
  | cons k ks ih => simp [maxEntryL, ih]

theorem maxEntry_le_iff {S : Finset ℕ} {y : List ℕ} {ks : List CT} {n : ℕ} :
    maxEntry (node S y ks) ≤ n ↔ (∀ e ∈ y, e ≤ n) ∧ ∀ k ∈ ks, maxEntry k ≤ n := by
  rw [maxEntry, max_le_iff, foldr_max_le_iff, maxEntryL_le_iff]

theorem maxEntry_normF_le {S : Finset ℕ} {y : List ℕ} {K : List CT} {n : ℕ}
    (hy : ∀ e ∈ y, e ≤ n) (hK : ∀ k ∈ K, maxEntry k ≤ n) : maxEntry (normF S y (K.filter (keep S))) ≤ n := by
  have hF : ∀ k ∈ K.filter (keep S), maxEntry k ≤ n := fun k hk => hK k (List.mem_filter.1 hk).1
  generalize K.filter (keep S) = F at hF
  match F, hF with
  | [], _ =>
    rw [normF_nil, maxEntry_le_iff]
    exact ⟨fun e he => hy e (List.mem_of_mem_take he), by simp⟩
  | [k], hF =>
    rw [normF_single]
    split_ifs with hS
    · obtain ⟨Sk, yk, kk⟩ := k
      have hk := maxEntry_le_iff.1 (hF (node Sk yk kk) (by simp))
      rw [maxEntry_le_iff]
      refine ⟨fun e he => ?_, hk.2⟩
      rcases List.mem_append.1 (mem_of_mem_typical he) with h | h
      · exact hy e h
      · exact hk.1 e h
    · rw [maxEntry_le_iff]
      refine ⟨hy, fun j hj => ?_⟩
      simp at hj; subst hj; exact hF _ (by simp)
  | a :: b :: t, hF =>
    rw [normF_ge2, maxEntry_le_iff]
    exact ⟨hy, fun k hk => hF k (mem_sortKids.1 hk)⟩

mutual
theorem maxEntry_norm_le_rec : ∀ q : CT, maxEntry (norm q) ≤ maxEntry q
  | node S y ks => by
    have h := (maxEntry_le_iff (n := maxEntry (node S y ks))).1 le_rfl
    have hL := maxEntryL_norm_le_rec ks
    rw [norm_node']
    apply maxEntry_normF_le h.1
    intro k hk
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
    exact (maxEntry_norm_le_mem_rec ks k0 hk0).trans (h.2 k0 hk0)
theorem maxEntryL_norm_le_rec : ∀ ks : List CT, maxEntryL (normL ks) ≤ maxEntryL ks
  | [] => le_rfl
  | k :: ks => by
    simp only [normL, maxEntryL]
    exact max_le_max (maxEntry_norm_le_rec k) (maxEntryL_norm_le_rec ks)
theorem maxEntry_norm_le_mem_rec : ∀ (ks : List CT), ∀ k ∈ ks, maxEntry (norm k) ≤ maxEntry k
  | [], k, hk => by simp at hk
  | k' :: ks, k, hk => by
    rcases List.mem_cons.1 hk with e | hk
    · rw [e]; exact maxEntry_norm_le_rec k'
    · exact maxEntry_norm_le_mem_rec ks k hk
end

theorem maxEntry_norm_le_triple : (type_of% @maxEntry_norm_le_rec) ∧ (type_of% @maxEntryL_norm_le_rec) ∧ (type_of% @maxEntry_norm_le_mem_rec) :=
  ⟨@maxEntry_norm_le_rec, @maxEntryL_norm_le_rec, @maxEntry_norm_le_mem_rec⟩

theorem maxEntry_norm_le : type_of% @maxEntry_norm_le_rec := maxEntry_norm_le_triple.1

mutual
theorem maxEntry_relabel_rec (f : Finset ℕ → Finset ℕ) : ∀ q : CT, maxEntry (relabel f q) = maxEntry q
  | node S y ks => by simp only [relabel, maxEntry, maxEntryL_relabelL_rec f ks]
theorem maxEntryL_relabelL_rec (f : Finset ℕ → Finset ℕ) : ∀ ks : List CT, maxEntryL (relabelL f ks) = maxEntryL ks
  | [] => rfl
  | k :: ks => by simp only [relabelL, maxEntryL, maxEntry_relabel_rec f k, maxEntryL_relabelL_rec f ks]
end

theorem maxEntry_relabel_pair : (type_of% @maxEntry_relabel_rec) ∧ (type_of% @maxEntryL_relabelL_rec) :=
  ⟨@maxEntry_relabel_rec, @maxEntryL_relabelL_rec⟩

theorem maxEntry_relabel : type_of% @maxEntry_relabel_rec := maxEntry_relabel_pair.1

end CT

end Lax689794Proofs.Chars

end SourceModule28

-- Lax689794Proofs.Seq.Transport
section SourceModule30

/-!
# Split transport (S1): the sequence-level heart of the introduce transition

`Dom` transports splits in both directions:

* `split_transport_up`: if `y ≺ a` and `a` is split (exactly, or by duplicating one entry), then `y`
  has a split (a `splits` pair of Def. 3.10) whose two parts dominate the two parts of `a`;
* `split_transport_down`: if `τ a ≺ y` and `(d₁, d₂)` is a split of `y`, then `a` has an exact split
  whose typical parts dominate `d₁, d₂`.

Both are corollaries of one *core lemma* (`dom_append_split`): if `s ≺ w₁ ++ w₂` (with `w₁, w₂ ≠ []`)
then `s` itself splits as `s₁, s₂` (`IsSplit`) with `s₁ ≺ w₁`, `s₂ ≺ w₂`.  The core lemma is the cut
of an extension of `s` at an arbitrary index (`ext_split_cases`), which either falls between two
blocks (an exact split) or inside a block (a split with one entry duplicated).

No typicality hypothesis is needed anywhere (the blueprint's `typical y = y` is redundant).
-/

namespace Lax689794Proofs.Seq

/-- `a₁, a₂` is a split of the *exact* sequence `a`: either `a = a₁ ++ a₂` with both parts non-empty
(a cut between two entries), or `a = p ++ x :: q`, `a₁ = p ++ [x]`, `a₂ = x :: q` (a cut *at* an
entry, which is duplicated).  Both parts are non-empty. -/
def IsSplit (a a₁ a₂ : List ℕ) : Prop :=
  (a₁ ≠ [] ∧ a₂ ≠ [] ∧ a = a₁ ++ a₂) ∨ ∃ p x q, a = p ++ x :: q ∧ a₁ = p ++ [x] ∧ a₂ = x :: q

/-! ### Cutting an extension at an arbitrary index -/

theorem ext_append_split {w₁ w₂ v : List ℕ} (h : Ext (w₁ ++ w₂) v) :
    ∃ v₁ v₂, v = v₁ ++ v₂ ∧ Ext w₁ v₁ ∧ Ext w₂ v₂ := by
  obtain ⟨a1, a2, rfl, h1, h2⟩ := ext_cut w₁.length h
  rw [List.take_left' rfl] at h1
  rw [List.drop_left' rfl] at h2
  exact ⟨a1, a2, rfl, h1, h2⟩

theorem ext_dup (p q : List ℕ) (x : ℕ) : Ext (p ++ x :: q) ((p ++ [x]) ++ x :: q) := by
  have h : Ext (x :: q) (x :: x :: q) :=
    ext_cons_iff.mpr ⟨1, q, by simp [List.replicate_succ], Ext.refl q⟩
  have := Ext.append (Ext.refl p) h
  simpa using this

theorem ext_single_replicate {x m : ℕ} (hm : 1 ≤ m) : Ext [x] (List.replicate m x) := by
  simpa using ext_replicate (x := x) (p := 1) (q := m) le_rfl hm

/-- **Cut of an extension.**  An extension of `t` that is written `w₁ ++ w₂` (both non-empty) comes
from a cut of `t` between two entries, or at one entry (which is then shared). -/
theorem ext_split_cases : ∀ {t w₁ w₂ : List ℕ}, Ext t (w₁ ++ w₂) → w₁ ≠ [] → w₂ ≠ [] →
    (∃ t₁ t₂, t = t₁ ++ t₂ ∧ Ext t₁ w₁ ∧ Ext t₂ w₂) ∨
    (∃ p z q, t = p ++ z :: q ∧ Ext (p ++ [z]) w₁ ∧ Ext (z :: q) w₂) := by
  intro t
  induction t with
  | nil =>
    intro w₁ w₂ h h1 _
    rw [ext_nil_iff] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 h1
  | cons x t ih =>
    intro w₁ w₂ h h1 h2
    obtain ⟨p, u, hw, hu⟩ := ext_cons_iff.mp h
    rcases List.append_eq_append_iff.mp hw with ⟨a', hrep, hw2⟩ | ⟨c', hw1, hu'⟩
    · -- the cut falls inside the first block of `x`
      obtain ⟨hlen, hw1, ha'⟩ := List.replicate_eq_append_iff.mp hrep
      by_cases ha0 : a' = []
      · subst ha0
        left
        refine ⟨[x], t, rfl, ?_, by simpa using (hw2 ▸ hu)⟩
        rw [hw1]
        exact ext_single_replicate (by
          have : w₁.length ≠ 0 := by simpa using h1
          omega)
      · right
        refine ⟨[], x, t, rfl, ?_, ?_⟩
        · rw [hw1]
          simp only [List.nil_append]
          exact ext_single_replicate (by
            have : w₁.length ≠ 0 := by simpa using h1
            omega)
        · refine ext_cons_iff.mpr ⟨a'.length - 1, u, ?_, hu⟩
          have : a'.length ≠ 0 := by simpa using ha0
          rw [hw2, ha']
          have hh : a'.length - 1 + 1 = a'.length := by omega
          simp [hh]
    · -- the cut falls after the first block of `x`
      by_cases hc0 : c' = []
      · subst hc0
        left
        rw [hu', List.nil_append] at hu
        refine ⟨[x], t, rfl, ?_, hu⟩
        rw [hw1]
        simpa using ext_single_replicate (x := x) (m := p + 1) (by omega)
      · rw [hu'] at hu
        rcases ih hu hc0 h2 with ⟨t₁, t₂, rfl, e1, e2⟩ | ⟨p', z, q, rfl, e1, e2⟩
        · left
          exact ⟨x :: t₁, t₂, rfl, ext_cons_iff.mpr ⟨p, c', hw1, e1⟩, e2⟩
        · right
          refine ⟨x :: p', z, q, rfl, ?_, e2⟩
          exact ext_cons_iff.mpr ⟨p, c', hw1, e1⟩

theorem ne_nil_of_ext {u w : List ℕ} (h : Ext u w) (hw : w ≠ []) : u ≠ [] := by
  rintro rfl
  exact hw (ext_nil_iff.mp h)

/-! ### The core lemma -/

/-- **Core.**  If `s ≺ w₁ ++ w₂` with `w₁, w₂` non-empty, then `s` splits into `s₁, s₂` with
`s₁ ≺ w₁` and `s₂ ≺ w₂`. -/
theorem dom_append_split {s w₁ w₂ : List ℕ} (h : Dom s (w₁ ++ w₂)) (h1 : w₁ ≠ []) (h2 : w₂ ≠ []) :
    ∃ s₁ s₂, IsSplit s s₁ s₂ ∧ Dom s₁ w₁ ∧ Dom s₂ w₂ := by
  obtain ⟨s', v, hs, hv, hle⟩ := h
  obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := ext_append_split hv
  have hle₁ : LeSeq (s'.take v₁.length) v₁ := List.forall₂_take_append s' v₁ v₂ hle
  have hle₂ : LeSeq (s'.drop v₁.length) v₂ := List.forall₂_drop_append s' v₁ v₂ hle
  have hs' : s' = s'.take v₁.length ++ s'.drop v₁.length := (List.take_append_drop _ _).symm
  set c₁ := s'.take v₁.length with hc₁
  set c₂ := s'.drop v₁.length with hc₂
  have hv₁0 : v₁ ≠ [] := by
    intro h0; subst h0; exact h1 (ext_nil_right.mp hv₁)
  have hv₂0 : v₂ ≠ [] := by
    intro h0; subst h0; exact h2 (ext_nil_right.mp hv₂)
  have hc₁0 : c₁ ≠ [] := by
    intro h0; rw [h0] at hle₁; exact hv₁0 (List.forall₂_nil_left_iff.mp hle₁)
  have hc₂0 : c₂ ≠ [] := by
    intro h0; rw [h0] at hle₂; exact hv₂0 (List.forall₂_nil_left_iff.mp hle₂)
  rw [hs'] at hs
  rcases ext_split_cases hs hc₁0 hc₂0 with ⟨t₁, t₂, rfl, e1, e2⟩ | ⟨p, z, q, rfl, e1, e2⟩
  · exact ⟨t₁, t₂, Or.inl ⟨ne_nil_of_ext e1 hc₁0, ne_nil_of_ext e2 hc₂0, rfl⟩,
      ⟨c₁, v₁, e1, hv₁, hle₁⟩, ⟨c₂, v₂, e2, hv₂, hle₂⟩⟩
  · exact ⟨p ++ [z], z :: q, Or.inr ⟨p, z, q, rfl, rfl, rfl⟩,
      ⟨c₁, v₁, e1, hv₁, hle₁⟩, ⟨c₂, v₂, e2, hv₂, hle₂⟩⟩

/-! ### Splits and `IsSplit` -/

/-- A split in the sense of `splits` is an `IsSplit`. -/
theorem isSplit_of_mem_splits {y d₁ d₂ : List ℕ} (h : (d₁, d₂) ∈ splits y) : IsSplit y d₁ d₂ := by
  rcases mem_splits.mp h with ⟨f, hf1, hf2, rfl, rfl⟩ | ⟨f, hf1, hf2, rfl, rfl⟩
  · right
    refine ⟨y.take (f - 1), y[f - 1], y.drop f, ?_, ?_, ?_⟩
    · have hd : y.drop (f - 1) = y[f - 1] :: y.drop f := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2; omega
      conv_lhs => rw [← List.take_append_drop (f - 1) y]
      rw [hd]
    · have := List.take_succ_eq_append_getElem (l := y) (i := f - 1) (by omega)
      rwa [Nat.sub_add_cancel hf1] at this
    · rw [List.drop_eq_getElem_cons (by omega)]
      congr 2; omega
  · left
    refine ⟨?_, ?_, (List.take_append_drop f y).symm⟩
    · intro h0
      have h1 : (y.take f).length = f := by simp; omega
      rw [h0] at h1; simp at h1; omega
    · intro h0
      have h1 : (y.drop f).length = y.length - f := by simp
      rw [h0] at h1; simp at h1; omega

/-- An `IsSplit` is a split in the sense of `splits`. -/
theorem mem_splits_of_isSplit {y d₁ d₂ : List ℕ} (h : IsSplit y d₁ d₂) : (d₁, d₂) ∈ splits y := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨p, x, q, rfl, rfl, rfl⟩
  · refine mem_splits.mpr (Or.inr ⟨d₁.length, List.length_pos_iff.mpr h1, ?_, ?_, ?_⟩)
    · simp; exact List.length_pos_iff.mpr h2
    · exact (List.take_left' rfl).symm
    · exact (List.drop_left' rfl).symm
  · refine mem_splits.mpr (Or.inl ⟨p.length + 1, by omega, by simp, ?_, ?_⟩)
    · have : p ++ x :: q = (p ++ [x]) ++ q := by simp
      rw [this, List.take_left' (by simp)]
    · rw [Nat.add_sub_cancel]
      exact (List.drop_left' rfl).symm

/-- An exact sequence is `≡` to the concatenation of the two parts of any of its splits (it is
an extension of it, or equal to it). -/
theorem IsSplit.dom_append {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : Dom a (a₁ ++ a₂) := by
  rcases h with ⟨-, -, rfl⟩ | ⟨p, x, q, rfl, rfl, rfl⟩
  · exact Dom.refl _
  · exact (domEquiv_of_ext (ext_dup p q x)).2

theorem IsSplit.ne_nil_left {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : a₁ ≠ [] := by
  rcases h with ⟨h1, -, -⟩ | ⟨p, x, q, -, rfl, -⟩
  · exact h1
  · simp

theorem IsSplit.ne_nil_right {a a₁ a₂ : List ℕ} (h : IsSplit a a₁ a₂) : a₂ ≠ [] := by
  rcases h with ⟨-, h2, -⟩ | ⟨p, x, q, -, -, rfl⟩
  · exact h2
  · simp

/-! ### The two transports -/

/-- **Split transport, upwards** (general form, no typicality needed).  If `y ≺ a` and `a₁, a₂` is
a split of the exact sequence `a`, then some split of `y` has parts `≺ a₁`, `≺ a₂`. -/
theorem split_up_of_dom {y a a₁ a₂ : List ℕ} (h : Dom y a) (hs : IsSplit a a₁ a₂) :
    ∃ d₁ d₂, (d₁, d₂) ∈ splits y ∧ Dom d₁ a₁ ∧ Dom d₂ a₂ := by
  obtain ⟨d₁, d₂, hd, h1, h2⟩ := dom_append_split (h.trans hs.dom_append) hs.ne_nil_left
    hs.ne_nil_right
  exact ⟨d₁, d₂, mem_splits_of_isSplit hd, h1, h2⟩

end Lax689794Proofs.Seq

end SourceModule30

-- Lax689794Proofs.Chars.IntroPlansMem
section SourceModule31

/-!
# The options of `introPlans`, as inductively described result sets (work package C4, part 3)

`introPlans v N t` enumerates triples `(path, plan, result)`; only the *results* matter for the exact and typical
layers.  Here the set of results is described by recursive propositions in terms of `Seq.splits` (the enumeration by
`Cut`s and `List.range`s is turned into membership in `splits`):

* `WinR v t r c` — `(r, c)` is the replacement subtree and covered vertex set of a region `W` containing the first
  tree node of the run `t` (`winPlans v 0 t`);
* `KidR v ks kids c` — per kid: leave it, or continue into it;
* `WtopR v t r c` — `W` has its topmost node inside the run (`wtopPlans v t`);
* `AttR v N t r` — a new branch hangs at a node of the run (`attachPlans v N t`);
* `IR v N t r` — the results of `introPlans v N t` (inductive family: at the run, or inside a kid).

`mem_introPlans : (∃ path plan, (path, plan, r) ∈ introPlans v N t) ↔ IR v N t r`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## splits, with indices -/

theorem mem_splits_iff {y d1 d2 : List ℕ} : (d1, d2) ∈ splits y ↔
    (∃ f, f < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop f) ∨
    (∃ f, f + 1 < y.length ∧ d1 = y.take (f + 1) ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits]
  constructor
  · rintro (⟨f, h1, h2, rfl, rfl⟩ | ⟨f, h1, h2, rfl, rfl⟩)
    · left; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1⟩
    · right; exact ⟨f - 1, by omega, by congr 1; omega, by congr 1; omega⟩
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left; exact ⟨f + 1, by omega, by omega, rfl, by congr 1⟩
    · right; exact ⟨f + 1, by omega, by omega, rfl, rfl⟩

/-- Splits of a dropped sequence, in terms of the indices of the whole sequence. -/
theorem mem_splits_drop {y d1 d2 : List ℕ} {lo : ℕ} : (d1, d2) ∈ splits (y.drop lo) ↔
    (∃ f, lo ≤ f ∧ f < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop f) ∨
    (∃ f, lo ≤ f ∧ f + 1 < y.length ∧ d1 = (y.take (f + 1)).drop lo ∧ d2 = y.drop (f + 1)) := by
  rw [mem_splits_iff]
  simp only [List.length_drop]
  constructor
  · rintro (⟨f, h1, rfl, rfl⟩ | ⟨f, h1, rfl, rfl⟩)
    · left
      have e : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]
    · right
      have e : lo + f + 1 + 1 - lo = f + 1 + 1 := by omega
      have e' : lo + f + 1 - lo = f + 1 := by omega
      refine ⟨lo + f, by omega, by omega, ?_, ?_⟩
      · rw [List.drop_take, e']
      · rw [List.drop_drop]; congr 1
  · rintro (⟨f, hlo, h1, rfl, rfl⟩ | ⟨f, hlo, h1, rfl, rfl⟩)
    · left
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega
    · right
      have e : f + 1 - lo = f - lo + 1 := by omega
      refine ⟨f - lo, by omega, ?_, ?_⟩
      · rw [List.drop_take, e]
      · rw [List.drop_drop]; congr 1; omega

/-! ## the descriptions -/

/-! ## `winPlans` and `kidChoices` -/

theorem foldl_union_cov (S : Finset ℕ) (l : List (Option WPlan × CT × Finset ℕ)) :
    l.foldl (fun a c => a ∪ c.2.2) S = S ∪ l.foldl (fun a c => a ∪ c.2.2) ∅ := by
  induction l generalizing S with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih (S ∪ c.2.2), ih (∅ ∪ c.2.2)]
    simp [Finset.union_assoc]

mutual
theorem winPlans_mem_rec (v : ℕ) (lo : ℕ) : ∀ (t : CT) (r : CT) (c : Finset ℕ),
    (∃ w, (w, r, c) ∈ winPlans v lo t) ↔ WinR v (node t.S (t.y.drop lo) t.kids) r c
  | node S y ks, r, c => by
    simp only [CT.S, CT.y, CT.kids, winPlans, List.mem_append, List.mem_map, WinR]
    constructor
    · rintro ⟨w, ((⟨f, hf, h⟩ | ⟨f, hf, h⟩) | ⟨combo, hcombo, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; left; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        rw [List.mem_range'_1] at hf
        refine ⟨_, _, ?_, rfl, rfl⟩
        rw [mem_splits_drop]; right; exact ⟨f, hf.1, by omega, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨combo.map (·.2.1), combo.foldl (fun a c => a ∪ c.2.2) ∅,
          (kidChoices_mem_rec v ks _ _).1 ⟨combo, hcombo, rfl, rfl⟩, rfl, foldl_union_cov _ _⟩
    · rintro (⟨d1, d2, hd, rfl, rfl⟩ | ⟨kids, cv, hk, rfl, rfl⟩)
      · rw [mem_splits_drop] at hd
        rcases hd with ⟨f, hlo, hf, rfl, rfl⟩ | ⟨f, hlo, hf, rfl, rfl⟩
        · exact ⟨_, Or.inl (Or.inl ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
        · exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range'_1.2 ⟨hlo, by omega⟩, rfl⟩)⟩
      · obtain ⟨combo, hcombo, rfl, rfl⟩ := (kidChoices_mem_rec v ks kids cv).2 hk
        exact ⟨_, Or.inr ⟨combo, hcombo, by rw [foldl_union_cov]⟩⟩
theorem kidChoices_mem_rec (v : ℕ) : ∀ (ks : List CT) (kids : List CT) (cv : Finset ℕ),
    (∃ combo ∈ kidChoices v ks, combo.map (·.2.1) = kids ∧ combo.foldl (fun a c => a ∪ c.2.2) ∅ = cv) ↔
      KidR v ks kids cv
  | [], kids, cv => by
    simp only [kidChoices, List.mem_singleton, KidR]
    constructor
    · rintro ⟨combo, rfl, rfl, rfl⟩; simp
    · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
  | k :: ks, kids, cv => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map, KidR]
    constructor
    · rintro ⟨combo, ⟨o, ho, combo', hcombo', rfl⟩, rfl, rfl⟩
      have hrec := (kidChoices_mem_rec v ks (combo'.map (·.2.1)) (combo'.foldl (fun a c => a ∪ c.2.2) ∅)).1
        ⟨combo', hcombo', rfl, rfl⟩
      refine ⟨o.2.1, combo'.map (·.2.1), o.2.2, combo'.foldl (fun a c => a ∪ c.2.2) ∅, rfl, ?_, ?_, hrec⟩
      · simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · rcases List.mem_cons.1 ho with rfl | ho2
        · left; exact ⟨rfl, rfl⟩
        · right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho2
          have := (winPlans_mem_rec v 0 k p.2.1 p.2.2).1 ⟨p.1, hp⟩
          cases k with
          | node Sk yk kk => exact this
    · rintro ⟨k', kids', c1, c2, rfl, rfl, hk, hrec⟩
      obtain ⟨combo', hcombo', rfl, rfl⟩ := (kidChoices_mem_rec v ks kids' c2).2 hrec
      rcases hk with ⟨hk1, rfl⟩ | hw
      · subst hk1
        refine ⟨(none, k', ∅) :: combo', ⟨(none, k', ∅), by simp, combo', hcombo', rfl⟩, rfl, ?_⟩
        simp only [List.foldl_cons]
        rw [foldl_union_cov]; simp
      · obtain ⟨w, hw'⟩ := (winPlans_mem_rec v 0 k k' c1).2 (by cases k with | node Sk yk kk => exact hw)
        refine ⟨(some w, k', c1) :: combo', ⟨(some w, k', c1), ?_, combo', hcombo', rfl⟩, rfl, ?_⟩
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(w, k', c1), hw', rfl⟩)
        · simp only [List.foldl_cons]
          rw [foldl_union_cov]; simp
end

theorem winPlans_mem_pair : (type_of% @winPlans_mem_rec) ∧ (type_of% @kidChoices_mem_rec) :=
  ⟨@winPlans_mem_rec, @kidChoices_mem_rec⟩

theorem winPlans_mem : type_of% @winPlans_mem_rec := winPlans_mem_pair.1

/-! ## `wtopPlans` and `attachPlans` -/

theorem winPlans_mem0 (v : ℕ) (k : CT) (r : CT) (c : Finset ℕ) :
    (∃ w, (w, r, c) ∈ winPlans v 0 k) ↔ WinR v k r c := by
  rw [winPlans_mem]
  cases k with
  | node Sk yk kk => exact Iff.rfl

theorem wtopPlans_mem (v : ℕ) (t : CT) (r : CT) (c : Finset ℕ) :
    (∃ p, (p, r, c) ∈ wtopPlans v t) ↔ WtopR v t r c := by
  cases t with
  | node S y ks =>
    simp only [wtopPlans, WtopR, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨pl, ((⟨⟨w, r0, c0⟩, hp, h⟩ | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩) | ⟨f, hf, ⟨w, r0, c0⟩, hp, h⟩)⟩
      · left
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact (winPlans_mem0 v (node S y ks) r0 c0).1 ⟨w, hp⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v f (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
      · right
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        refine ⟨_, _, r0, ?_, (winPlans_mem v (f + 1) (node S y ks) r0 c0).1 ⟨w, hp⟩, rfl⟩
        have := List.mem_range.1 hf
        rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
    · rintro (hw | ⟨d1, d2, X, hd, hw, rfl⟩)
      · obtain ⟨w, hp⟩ := (winPlans_mem0 v (node S y ks) r c).2 hw
        exact ⟨_, Or.inl (Or.inl ⟨(w, r, c), hp, rfl⟩)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v f (node S y ks) X c).2 hw
          exact ⟨_, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, (w, X, c), hp, rfl⟩)⟩
        · obtain ⟨w, hp⟩ := (winPlans_mem v (f + 1) (node S y ks) X c).2 hw
          exact ⟨_, Or.inr ⟨f, List.mem_range.2 (by omega), (w, X, c), hp, rfl⟩⟩

theorem attachPlans_mem (v : ℕ) (N : Finset ℕ) (t : CT) (r : CT) :
    (∃ p, (p, r) ∈ attachPlans v N t) ↔ AttR v N t r := by
  cases t with
  | node S y ks =>
    simp only [attachPlans, AttR, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨pl, ⟨chain, M⟩, hcm, ((h | ⟨f, hf, h⟩) | ⟨f, hf, h⟩)⟩
      · refine ⟨chain, M, hcm, Or.inl ?_⟩
        simp only [Prod.mk.injEq] at h
        exact h.2
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop f, ?_, ?_⟩⟩
        · rw [mem_splits_iff]; left; exact ⟨f, List.mem_range.1 hf, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
      · refine ⟨chain, M, hcm, Or.inr ⟨y.take (f + 1), y.drop (f + 1), ?_, ?_⟩⟩
        · have := List.mem_range.1 hf
          rw [mem_splits_iff]; right; exact ⟨f, by omega, rfl, rfl⟩
        · simp only [Prod.mk.injEq] at h
          exact h.2.symm
    · rintro ⟨chain, M, hcm, (rfl | ⟨d1, d2, hd, rfl⟩)⟩
      · exact ⟨_, (chain, M), hcm, Or.inl (Or.inl rfl)⟩
      · rw [mem_splits_iff] at hd
        rcases hd with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · exact ⟨_, (chain, M), hcm, Or.inl (Or.inr ⟨f, List.mem_range.2 hf, rfl⟩)⟩
        · exact ⟨_, (chain, M), hcm, Or.inr ⟨f, List.mem_range.2 (by omega), rfl⟩⟩

/-! ## `introPlans` -/

theorem IR_to_introKids (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) (k : CT) (r' : CT)
    (hk : ∃ path plan, (path, plan, r') ∈ introPlans v N k) :
    ∀ (pre0 pre post : List CT),
      ∃ path plan, (path, plan, node S y (pre0 ++ pre ++ r' :: post)) ∈ introKids v N S y pre0 (pre ++ k :: post) := by
  intro pre0 pre
  induction pre generalizing pre0 with
  | nil =>
    intro post
    obtain ⟨path, plan, hp⟩ := hk
    refine ⟨pre0.length :: path, plan, ?_⟩
    simp only [introKids, List.mem_append, List.mem_map, List.nil_append, List.append_nil]
    left
    exact ⟨(path, plan, r'), hp, rfl⟩
  | cons k0 pre ih =>
    intro post
    obtain ⟨path, plan, hp⟩ := ih (pre0 ++ [k0]) post
    refine ⟨path, plan, ?_⟩
    simp only [introKids, List.cons_append, List.mem_append]
    right
    simpa [List.append_assoc] using hp

mutual
theorem introPlans_toIR_rec (v : ℕ) (N : Finset ℕ) : ∀ (t : CT) (r : CT),
    (∃ path plan, (path, plan, r) ∈ introPlans v N t) → IR v N t r
  | node S y ks, r, h => by
    obtain ⟨pa, pl, h⟩ := h
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    rcases h with (⟨⟨p, r0, c0⟩, ⟨hp, hN⟩, h⟩ | h) | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact IR.top ((wtopPlans_mem v (node S y ks) r0 c0).1 ⟨p, hp⟩) hN
    · split_ifs at h with hNS
      · simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨⟨p, r0⟩, hp, -, -, rfl⟩ := h
        exact IR.att hNS ((attachPlans_mem v N (node S y ks) r0).1 ⟨p, hp⟩)
      · simp at h
    · obtain ⟨pre2, k, post, r', rfl, hk, rfl⟩ := introKids_toIR_rec v N S y ks [] r ⟨pa, pl, h⟩
      simpa using IR.kid (pre := pre2) (post := post) hk
theorem introKids_toIR_rec (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) :
    ∀ (ks pre : List CT) (r : CT), (∃ path plan, (path, plan, r) ∈ introKids v N S y pre ks) →
      ∃ pre2 k post r', ks = pre2 ++ k :: post ∧ IR v N k r' ∧ r = node S y (pre ++ pre2 ++ r' :: post)
  | [], pre, r, h => by obtain ⟨pa, pl, h⟩ := h; simp [introKids] at h
  | k :: post, pre, r, h => by
    obtain ⟨pa, pl, h⟩ := h
    simp only [introKids, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨path, plan, r'⟩, hp, h⟩ | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨[], k, post, r', rfl, introPlans_toIR_rec v N k r' ⟨path, plan, hp⟩, by simp⟩
    · obtain ⟨pre2, k2, post2, r2, rfl, hk, rfl⟩ := introKids_toIR_rec v N S y post (pre ++ [k]) r ⟨pa, pl, h⟩
      exact ⟨k :: pre2, k2, post2, r2, by simp, hk, by simp⟩
end

theorem introPlans_toIR_pair : (type_of% @introPlans_toIR_rec) ∧ (type_of% @introKids_toIR_rec) :=
  ⟨@introPlans_toIR_rec, @introKids_toIR_rec⟩

theorem introPlans_toIR : type_of% @introPlans_toIR_rec := introPlans_toIR_pair.1

theorem IR_toPlans (v : ℕ) (N : Finset ℕ) {t r : CT} (h : IR v N t r) :
    ∃ path plan, (path, plan, r) ∈ introPlans v N t := by
  induction h with
  | @top S y ks r c hw hN =>
    obtain ⟨p, hp⟩ := (wtopPlans_mem v (node S y ks) r c).2 hw
    refine ⟨[], p, ?_⟩
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨(p, r, c), ⟨hp, hN⟩, rfl⟩)
  | @att S y ks r hNS ha =>
    obtain ⟨p, hp⟩ := (attachPlans_mem v N (node S y ks) r).2 ha
    refine ⟨[], p, ?_⟩
    simp only [introPlans, List.mem_append, if_pos hNS]
    exact Or.inl (Or.inr (List.mem_map.2 ⟨(p, r), hp, rfl⟩))
  | @kid S y pre k post r' hk ih =>
    obtain ⟨path, plan, hp⟩ := IR_to_introKids v N S y k r' ih [] pre post
    refine ⟨path, plan, ?_⟩
    simp only [introPlans, List.mem_append]
    right
    simpa using hp

end Lax689794Proofs.Chars

end SourceModule31

-- Lax689794Proofs.Chars.IntroMono
section SourceModule32

/-!
# `introC_mono` (work package C4, part 4)

The options of the introduction are monotone for `DomC`: `IR_mono` says that for `DomC t t'` every option `r'` of
`t'` is `DomC`-dominated by an option `r` of `t` (raw results, before `norm`); `introC_mono` follows by `norm_mono`.

The engine is the split transport of `Seq/Transport.lean`: a cut of the (longer, larger) sequence `y'` is an `IsSplit`
of it, `split_up_of_dom` produces a split of `y` whose parts dominate the two parts.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem dom_plus1 {a b : List ℕ} (h : Dom a b) : Dom (plus1 a) (plus1 b) :=
  Dom.map_mono (fun x y h => Nat.add_le_add_right h 1) h

theorem domCL_append : ∀ {a b c d : List CT}, DomCL a b → DomCL c d → DomCL (a ++ c) (b ++ d)
  | [], [], c, d, _, h2 => h2
  | [], _ :: _, _, _, h1, _ => h1.elim
  | _ :: _, [], _, _, h1, _ => h1.elim
  | a :: as, b :: bs, c, d, h1, h2 => ⟨h1.1, domCL_append h1.2 h2⟩

theorem domCL_split {ks : List CT} : ∀ {pre : List CT} {k : CT} {post : List CT},
    DomCL ks (pre ++ k :: post) →
    ∃ pre0 k0 post0, ks = pre0 ++ k0 :: post0 ∧ DomCL pre0 pre ∧ DomC k0 k ∧ DomCL post0 post := by
  intro pre
  induction pre generalizing ks with
  | nil =>
    intro k post h
    cases ks with
    | nil => exact h.elim
    | cons k0 ks0 => exact ⟨[], k0, ks0, rfl, trivial, h.1, h.2⟩
  | cons p pre ih =>
    intro k post h
    cases ks with
    | nil => exact h.elim
    | cons k1 ks1 =>
      obtain ⟨pre0, k0, post0, rfl, h1, h2, h3⟩ := ih (ks := ks1) h.2
      exact ⟨k1 :: pre0, k0, post0, rfl, ⟨h.1, h1⟩, h2, h3⟩

mutual
theorem winR_mono_rec (v : ℕ) : ∀ (t t' : CT), DomC t t' → ∀ (r' : CT) (c : Finset ℕ), WinR v t' r' c →
    ∃ r, WinR v t r c ∧ DomC r r'
  | node S y ks, node S' y' ks', h, r', c, hw => by
    obtain ⟨rfl, hy, hk⟩ := h
    rcases hw with ⟨d1', d2', hd', rfl, rfl⟩ | ⟨kids', cv, hkid, rfl, rfl⟩
    · obtain ⟨d1, d2, hd, h1, h2⟩ := split_up_of_dom hy (isSplit_of_mem_splits hd')
      exact ⟨_, Or.inl ⟨d1, d2, hd, rfl, rfl⟩, rfl, dom_plus1 h1, ⟨⟨rfl, h2, hk⟩, trivial⟩⟩
    · obtain ⟨kids, hkid2, hk2⟩ := kidR_mono_rec v ks ks' hk kids' cv hkid
      exact ⟨_, Or.inr ⟨kids, cv, hkid2, rfl, rfl⟩, rfl, dom_plus1 hy, hk2⟩
theorem kidR_mono_rec (v : ℕ) : ∀ (ks ks' : List CT), DomCL ks ks' → ∀ (kids' : List CT) (c : Finset ℕ),
    KidR v ks' kids' c → ∃ kids, KidR v ks kids c ∧ DomCL kids kids'
  | [], [], _, kids', c, hk => by obtain ⟨rfl, rfl⟩ := hk; exact ⟨[], ⟨rfl, rfl⟩, trivial⟩
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | k :: ks, k' :: ks', h, kids', c, hk => by
    obtain ⟨k'', kids'', c1, c2, rfl, rfl, hkk, hrec⟩ := hk
    obtain ⟨kidsR, hrec2, hd2⟩ := kidR_mono_rec v ks ks' h.2 kids'' c2 hrec
    rcases hkk with ⟨rfl, rfl⟩ | hw
    · exact ⟨k :: kidsR, ⟨k, kidsR, ∅, c2, rfl, rfl, Or.inl ⟨rfl, rfl⟩, hrec2⟩, h.1, hd2⟩
    · obtain ⟨r, hr, hd⟩ := winR_mono_rec v k k' h.1 k'' c1 hw
      exact ⟨r :: kidsR, ⟨r, kidsR, c1, c2, rfl, rfl, Or.inr hr, hrec2⟩, hd, hd2⟩
end

theorem winR_mono_pair : (type_of% @winR_mono_rec) ∧ (type_of% @kidR_mono_rec) :=
  ⟨@winR_mono_rec, @kidR_mono_rec⟩

theorem winR_mono : type_of% @winR_mono_rec := winR_mono_pair.1

theorem wtopR_mono (v : ℕ) {t t' : CT} (h : DomC t t') {r' : CT} {c : Finset ℕ} (hw : WtopR v t' r' c) :
    ∃ r, WtopR v t r c ∧ DomC r r' := by
  cases t with
  | node S y ks =>
    cases t' with
    | node S' y' ks' =>
      obtain ⟨rfl, hy, hk⟩ := h
      rcases hw with hw | ⟨d1', d2', X', hd', hX', rfl⟩
      · obtain ⟨r, hr, hd⟩ := winR_mono v (node S y ks) (node S y' ks') ⟨rfl, hy, hk⟩ r' c hw
        exact ⟨r, Or.inl hr, hd⟩
      · obtain ⟨d1, d2, hd, h1, h2⟩ := split_up_of_dom hy (isSplit_of_mem_splits hd')
        obtain ⟨X, hX, hXd⟩ := winR_mono v (node S d2 ks) (node S d2' ks') ⟨rfl, h2, hk⟩ X' c hX'
        exact ⟨node S d1 [X], Or.inr ⟨d1, d2, X, hd, hX, rfl⟩, ⟨rfl, h1, ⟨hXd, trivial⟩⟩⟩

theorem attR_mono (v : ℕ) (N : Finset ℕ) {t t' : CT} (h : DomC t t') {r' : CT} (ha : AttR v N t' r') :
    ∃ r, AttR v N t r ∧ DomC r r' := by
  cases t with
  | node S y ks =>
    cases t' with
    | node S' y' ks' =>
      obtain ⟨rfl, hy, hk⟩ := h
      obtain ⟨chain, M, hcm, hr⟩ := ha
      rcases hr with rfl | ⟨d1', d2', hd', rfl⟩
      · refine ⟨node S y (ks ++ [pathSubtree v chain M]), ⟨chain, M, hcm, Or.inl rfl⟩, rfl, hy, ?_⟩
        exact domCL_append hk ⟨DomC.refl _, trivial⟩
      · obtain ⟨d1, d2, hd, h1, h2⟩ := split_up_of_dom hy (isSplit_of_mem_splits hd')
        exact ⟨node S d1 [pathSubtree v chain M, node S d2 ks], ⟨chain, M, hcm, Or.inr ⟨d1, d2, hd, rfl⟩⟩,
          rfl, h1, ⟨DomC.refl _, ⟨rfl, h2, hk⟩, trivial⟩⟩

/-- **Monotonicity of the options** (raw results). -/
theorem IR_mono (v : ℕ) (N : Finset ℕ) {t' r' : CT} (h : IR v N t' r') :
    ∀ t : CT, DomC t t' → ∃ r, IR v N t r ∧ DomC r r' := by
  induction h with
  | @top S y ks r c hw hN =>
    intro t ht
    cases t with
    | node S0 y0 ks0 =>
      obtain ⟨rfl, -, -⟩ := id ht
      obtain ⟨r0, hr0, hd⟩ := wtopR_mono v ht hw
      exact ⟨r0, IR.top hr0 hN, hd⟩
  | @att S y ks r hNS ha =>
    intro t ht
    cases t with
    | node S0 y0 ks0 =>
      obtain ⟨rfl, -, -⟩ := id ht
      obtain ⟨r0, hr0, hd⟩ := attR_mono v N ht ha
      exact ⟨r0, IR.att hNS hr0, hd⟩
  | @kid S y pre k post r' hk ih =>
    intro t ht
    cases t with
    | node S0 y0 ks0 =>
      obtain ⟨rfl, hy, hks⟩ := ht
      obtain ⟨pre0, k0, post0, rfl, h1, h2, h3⟩ := domCL_split hks
      obtain ⟨r0, hr0, hd⟩ := ih k0 h2
      exact ⟨node S0 y0 (pre0 ++ r0 :: post0), IR.kid hr0, rfl, hy,
        domCL_append h1 ⟨hd, h3⟩⟩

/-- `Dom` is monotone for the maximal entry. -/
theorem foldr_max_dom_le {a b : List ℕ} (h : Dom a b) : a.foldr max 0 ≤ b.foldr max 0 := by
  rw [foldr_max_le_iff]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h.exists_le hx
  have : y ≤ b.foldr max 0 := (foldr_max_le_iff.1 le_rfl) y hy
  omega

mutual
theorem maxEntry_dom_le_rec : ∀ {a b : CT}, DomC a b → maxEntry a ≤ maxEntry b
  | node S y ks, node S' y' ks', h => by
    obtain ⟨rfl, hy, hk⟩ := h
    simp only [maxEntry]
    exact max_le_max (foldr_max_dom_le hy) (maxEntryL_domL_le_rec hk)
theorem maxEntryL_domL_le_rec : ∀ {a b : List CT}, DomCL a b → maxEntryL a ≤ maxEntryL b
  | [], [], _ => le_rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | k :: ks, k' :: ks', h => by
    simp only [maxEntryL]
    exact max_le_max (maxEntry_dom_le_rec h.1) (maxEntryL_domL_le_rec h.2)
end

theorem maxEntry_dom_le_pair : (type_of% @maxEntry_dom_le_rec) ∧ (type_of% @maxEntryL_domL_le_rec) :=
  ⟨@maxEntry_dom_le_rec, @maxEntryL_domL_le_rec⟩

theorem maxEntry_dom_le : type_of% @maxEntry_dom_le_rec := maxEntry_dom_le_pair.1

/-- Membership in `introC` in terms of the described results. -/
theorem mem_introC {kmax v : ℕ} {N : Finset ℕ} {t c : CT} :
    c ∈ introC kmax v N t ↔ ∃ r, IR v N t r ∧ norm r = c ∧ c.maxEntry ≤ kmax := by
  unfold introC
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨⟨path, plan, r⟩, hp, rfl⟩, hk⟩
    exact ⟨r, introPlans_toIR v N t r ⟨path, plan, hp⟩, rfl, by simpa using hk⟩
  · rintro ⟨r, hr, rfl, hk⟩
    obtain ⟨path, plan, hp⟩ := IR_toPlans v N hr
    exact ⟨⟨⟨path, plan, r⟩, hp, rfl⟩, by simpa using hk⟩

/-- **`introC` is monotone** (Split transport lifted along the plans of the introduction). -/
theorem introC_mono (kmax v : ℕ) (N : Finset ℕ) {a a' : CT} (h : DomC a a') :
    ∀ c' ∈ introC kmax v N a', ∃ c ∈ introC kmax v N a, DomC c c' := by
  intro c' hc'
  obtain ⟨r', hr', rfl, hk⟩ := mem_introC.1 hc'
  obtain ⟨r, hr, hd⟩ := IR_mono v N hr' a h
  have hd' := norm_mono hd
  exact ⟨norm r, mem_introC.2 ⟨r, hr, rfl, (maxEntry_dom_le hd').trans hk⟩, hd'⟩

end Lax689794Proofs.Chars

end SourceModule32

-- Lax689794Proofs.Chars.MergeFinal
section SourceModule35

/-! ### `Lax689794Proofs.Chars.MergeCanon` -/

/-!
# The merged run is canonical, and its shape (C3)

`merge_canon`: the merged analysis `M` of `mergeAR A A' c = some M` is canonical (so `analyze B M.toRT = M`), has the
label of `A`, and the same vertices in its label tree.  Along the way: path bounds, `mergeChain` facts, `F4` lemmas.
-/

/-! ## lattice paths -/

/-! ## `mergeChain` -/

/-! ## aligned lists (four) -/

/-! ## `mergeAR` preserves the shape -/

/-! ### `Lax689794Proofs.Chars.MergeSpec` -/

/-!
# Sizes along the merged chain: `DomC` and the width (C3)

`merge_props`: for `mergeAR A A' c = some M`, the characteristic of `M` is dominated by the join option `c`, and if all
bags of the two analysed trees have at most `kmax` elements, so do all bags of `M.toRT`.
-/

/-! ## bags of a chain -/

/-! ## sizes -/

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

/-- Join, realised. -/
theorem realize_join {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {c : CT}
    (hc : c ∈ CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)) :
    ∃ t, PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by
  obtain ⟨t, -, h1, h2⟩ := mergeReal_spec hg ha hb hc
  exact ⟨t, h1, h2⟩

/-- **NEW** the join step of the extraction (uses `joinC_mono`, `mergeReal_spec`). -/
theorem realJoin_spec {adj : Adj} {a b : NT} {k : ℕ} {ta tb : RT} (hg : (NT.join a b).Good adj)
    (ha : PTD adj a k ta) (hb : PTD adj b k tb) {ca cb c : CT} (hca : DomC (ta.char a.bag) ca)
    (hcb : DomC (tb.char a.bag) cb) (hc : c ∈ CT.joinC (k + 1) ca cb) :
    ∃ t, realJoin (k + 1) a.bag ta tb c = some t ∧ PTD adj (.join a b) k t ∧ DomC (t.char a.bag) c := by
  obtain ⟨d, hd, hdc⟩ := joinC_mono (k + 1) hca hcb c hc
  have hsome : ((CT.joinC (k + 1) (ta.char a.bag) (tb.char a.bag)).find? (fun e => domCB e c)).isSome = true :=
    List.find?_isSome.2 ⟨d, hd, domCB_iff.2 hdc⟩
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hd0
  have hpred : DomC d0 c := domCB_iff.1 (List.find?_some (p := fun e => domCB e c) hd0)
  obtain ⟨t, ht, h1, h2⟩ := mergeReal_spec hg ha hb hmem
  refine ⟨t, ?_, h1, DomC.trans h2 hpred⟩
  unfold realJoin
  rw [hd0]
  exact ht

end Lax689794Proofs.Chars

end

end SourceModule35

-- Lax689794Proofs.Chars.Forget
section SourceModule37

/-!
# Forget (work package C1/C2a): `forgetC_wf`, `char_forget`

* `forgetC_wf` : `Wf B kmax c → Wf (B.erase x) kmax (forgetC x c)` (**new statement**).
* `char_forget` : the characteristic of a *connected* rooted tree relative to `B.erase x` is `forgetC x` of its
  characteristic relative to `B`.  (**Repaired statement**: the hypothesis `t.Conn` is necessary — without it the
  sorting of `norm` is not canonical and the equation is false; counterexample in the module docstring of
  `NormConfl`/the delivery report.)
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-- **`forgetC` preserves well-formedness.** -/
theorem forgetC_wf {B : Finset ℕ} {kmax : ℕ} {x : ℕ} {c : CT} (h : Wf B kmax c) :
    Wf (B.erase x) kmax (forgetC x c) := by
  have hc := conn_relabel_erase x c h.conn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold forgetC; rw [verts_norm, verts_relabel_erase, h.verts_eq]
  · exact good_norm _ (loc_relabel_erase x c (loc_of_good c h.good)) hc
  · exact conn_norm _ hc
  · exact (maxEntry_norm_le _).trans (by rw [maxEntry_relabel]; exact h.bounded)

end CT

end Lax689794Proofs.Chars

namespace Lax689794Proofs.Trees.RT

open Lax689794Proofs.Chars

theorem profL_eq_map (B : Finset ℕ) (ks : List RT) : profL B ks = ks.map (prof B) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [profL, ih]

mutual
theorem relabel_prof_erase_rec (B : Finset ℕ) (x : ℕ) : ∀ t : RT,
    CT.relabel (fun S => S.erase x) (prof B t) = prof (B.erase x) t
  | .node X ks => by
    rw [prof, prof, CT.relabel, relabelL_profL_erase_rec B x ks, Finset.inter_erase]
theorem relabelL_profL_erase_rec (B : Finset ℕ) (x : ℕ) : ∀ ks : List RT,
    CT.relabelL (fun S => S.erase x) (profL B ks) = profL (B.erase x) ks
  | [] => rfl
  | k :: ks => by
    rw [profL, profL, CT.relabelL, relabel_prof_erase_rec B x k, relabelL_profL_erase_rec B x ks]
end

theorem relabel_prof_erase_pair : (type_of% @relabel_prof_erase_rec) ∧ (type_of% @relabelL_profL_erase_rec) :=
  ⟨@relabel_prof_erase_rec, @relabelL_profL_erase_rec⟩

theorem relabel_prof_erase : type_of% @relabel_prof_erase_rec := relabel_prof_erase_pair.1

mutual
theorem mem_verts_prof_rec (B : Finset ℕ) : ∀ (t : RT) (v : ℕ), v ∈ CT.verts (prof B t) ↔ v ∈ t.verts ∧ v ∈ B
  | .node X ks, v => by
    rw [prof, CT.verts_node, RT.verts, Finset.mem_union, Finset.mem_union, Finset.mem_inter,
      mem_vertsL_profL_rec B ks v]
    tauto
theorem mem_vertsL_profL_rec (B : Finset ℕ) : ∀ (ks : List RT) (v : ℕ),
    v ∈ CT.vertsL (profL B ks) ↔ v ∈ RT.vertsL ks ∧ v ∈ B
  | [], v => by simp [profL, CT.vertsL, RT.vertsL]
  | k :: ks, v => by
    rw [profL, CT.vertsL, RT.vertsL, Finset.mem_union, Finset.mem_union, mem_verts_prof_rec B k v,
      mem_vertsL_profL_rec B ks v]
    tauto
end

theorem mem_verts_prof_pair : (type_of% @mem_verts_prof_rec) ∧ (type_of% @mem_vertsL_profL_rec) :=
  ⟨@mem_verts_prof_rec, @mem_vertsL_profL_rec⟩

theorem mem_verts_prof : type_of% @mem_verts_prof_rec := mem_verts_prof_pair.1

theorem S_prof (B : Finset ℕ) (t : RT) : (prof B t).S = t.rootBag ∩ B := by
  cases t; rfl

mutual
theorem yne_prof_rec (B : Finset ℕ) : ∀ t : RT, CT.YNe (prof B t)
  | .node X ks => by
    rw [prof, CT.YNe]
    exact ⟨by simp, yneL_profL_rec B ks⟩
theorem yneL_profL_rec (B : Finset ℕ) : ∀ ks : List RT, CT.YNeL (profL B ks)
  | [] => trivial
  | k :: ks => ⟨yne_prof_rec B k, yneL_profL_rec B ks⟩
end

theorem yne_prof_pair : (type_of% @yne_prof_rec) ∧ (type_of% @yneL_profL_rec) :=
  ⟨@yne_prof_rec, @yneL_profL_rec⟩

theorem yne_prof : type_of% @yne_prof_rec := yne_prof_pair.1

mutual
theorem conn_prof_rec (B : Finset ℕ) : ∀ t : RT, t.Conn → CT.Conn (prof B t)
  | .node X ks, h => by
    rw [prof, CT.conn_node]
    obtain ⟨h1, h2, h3⟩ := (RT.conn_node_iff X ks).1 h
    refine ⟨?_, ?_, ?_⟩
    · exact connL_profL_rec B ks h1
    · intro k hk v hv hvk
      rw [profL_eq_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk
      rw [Finset.mem_inter] at hv
      rw [mem_verts_prof] at hvk
      rw [S_prof, Finset.mem_inter]
      exact ⟨h2 k0 hk0 v hv.1 hvk.1, hv.2⟩
    · rw [profL_eq_map, List.pairwise_map]
      refine h3.imp ?_
      intro a b hab v hva hvb
      rw [mem_verts_prof] at hva hvb
      rw [Finset.mem_inter]
      exact ⟨hab v hva.1 hvb.1, hva.2⟩
theorem connL_profL_rec (B : Finset ℕ) : ∀ ks : List RT, (∀ k ∈ ks, k.Conn) → CT.ConnL (profL B ks)
  | [], _ => trivial
  | k :: ks, h => ⟨conn_prof_rec B k (h k (by simp)), connL_profL_rec B ks (fun j hj => h j (by simp [hj]))⟩
end

theorem conn_prof_pair : (type_of% @conn_prof_rec) ∧ (type_of% @connL_profL_rec) :=
  ⟨@conn_prof_rec, @connL_profL_rec⟩

theorem conn_prof : type_of% @conn_prof_rec := conn_prof_pair.1

end Lax689794Proofs.Trees.RT

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-- **Forget.**  The tree is unchanged, the boundary shrinks.  (Repaired statement: `t` must be connected.) -/
theorem char_forget (B : Finset ℕ) (x : ℕ) (t : RT) (ht : t.Conn) :
    t.char (B.erase x) = CT.forgetC x (t.char B) := by
  unfold RT.char CT.forgetC
  rw [CT.norm_relabel_norm x (RT.conn_prof B t ht) (RT.yne_prof B t), RT.relabel_prof_erase]

end Lax689794Proofs.Chars

end SourceModule37

-- Lax689794Proofs.Chars.Leaf
section SourceModule38

/-!
# The base case (work package C2a): `char_leaf`
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-- The base case: a partial decomposition of the empty graph has the initial characteristic. -/
theorem char_leaf {adj : Adj} {k : ℕ} (t : RT) (h : PTD adj .leaf k t) : t.char ∅ = CT.start := by
  obtain ⟨hTD, -⟩ := h
  have hv : t.verts = ∅ := hTD.verts_eq
  have hconn : CT.Conn (t.prof ∅) := RT.conn_prof ∅ t hTD.conn
  have hsub : CT.verts (t.prof ∅) ⊆ (t.prof ∅).S := by
    intro v hvv
    rw [RT.mem_verts_prof] at hvv
    exact absurd hvv.2 (by simp)
  unfold RT.char
  rw [CT.norm_collapse _ hconn hsub]
  cases t with
  | node X ks =>
    have hX : X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv'
      have : v ∈ (RT.node X ks).verts := by rw [RT.verts]; exact Finset.mem_union_left _ hv'
      rw [hv] at this; simp at this
    subst hX
    simp [RT.prof, CT.start, CT.S, CT.y]

end Lax689794Proofs.Chars

end SourceModule38

-- Lax689794Proofs.Chars.Extract
section SourceModule42

/-! ### `Lax689794Proofs.Chars.RealizeBranch` -/

/-!
# The new branch of an attach plan (work package C5, part 11)

`branchRT v chain M` (a chain of nested bags ending in the leaf `M ∪ {v}`) versus `pathSubtree v chain M`: profile,
vertices, tops, entries.  `Nest chain M top` says the chain is nested inside `top` and ends above `M`.
-/

/-! ## tops -/

/-! ## vertices and bags -/

/-! ### `Lax689794Proofs.Chars.RealizeAttChain` -/

/-!
# Attaching the branch to a chain (work package C5, part 12)

Lemmas about `addJunk` and the topology `TI` of a chain with an attached branch.
-/

/-! ### `Lax689794Proofs.Chars.RealizeAtt` -/

/-!
# The attach step realises `attachPlans` (work package C5, part 13)
-/

/-! ### `Lax689794Proofs.Chars.RealizeIR` -/

section

/-!
# The realisation of an introduce plan along a path (work package C5, part 14)

`ir_claim`: every plan of `introPlans v N (charF x)` is realised by `applyRun v plan path x`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## descending through a kid -/

theorem modifyNth_mid {α : Type} (f : α → α) : ∀ (l1 : List α) (a : α) (l2 : List α),
    modifyNth f l1.length (l1 ++ a :: l2) = l1 ++ f a :: l2 := by
  intro l1
  induction l1 with
  | nil => intro a l2; rfl
  | cons k l1 ih => intro a l2; simp only [List.length_cons, List.cons_append, modifyNth]; rw [ih]

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.RealizeFinal` -/

section

/-!
# `applyPlan_spec`, `realIntro_spec`, `realize_intro` (work package C5)

The realisation of an introduce plan.  **Repair**: all three statements get the hypothesis
`hs : ∀ u ∈ c.under, adj u v = true → adj v u = true` (the neighbours of `v` below are read through `adj v ·` in
`NT.Good`, but the graph of the tree decomposition is the *symmetric* closure `Adj.graph`; without `hs` an edge
`{v, w}` present only as `adj w v` would need a bag containing `v` and `w ∉ c.bag`, which no realisation provides).
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- **Introduce, realised.** -/
theorem realize_intro {adj : Adj} {v : ℕ} {c : NT} {k : ℕ} {t : RT} (hg : (NT.intro v c).Good adj)
    (hs : ∀ u ∈ c.under, adj u v = true → adj v u = true)
    (h : PTD adj c k t) {c' : CT} (hc' : c' ∈ CT.introC (k + 1) v (nbrs adj v c.bag) (t.char c.bag)) :
    ∃ t', PTD adj (.intro v c) k t' ∧ DomC (t'.char (insert v c.bag)) c' := by
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hc'
  obtain ⟨path, plan, hp⟩ := IR_toPlans v _ hr
  obtain ⟨h1, h2⟩ := applyPlan_spec hg hs h hp hk
  exact ⟨_, h1, h2⟩

/-- **The introduce step of the extraction.** -/
theorem realIntro_spec {adj : Adj} {v : ℕ} {c : NT} {k : ℕ} {t : RT} (hg : (NT.intro v c).Good adj)
    (hs : ∀ u ∈ c.under, adj u v = true → adj v u = true)
    (h : PTD adj c k t) {ca c' : CT} (hca : DomC (t.char c.bag) ca)
    (hc' : c' ∈ CT.introC (k + 1) v (nbrs adj v c.bag) ca) :
    ∃ t', realIntro (k + 1) v (nbrs adj v c.bag) c.bag t c' = some t' ∧ PTD adj (.intro v c) k t' ∧
      DomC (t'.char (insert v c.bag)) c' := by
  obtain ⟨d, hd, hdc⟩ := introC_mono (k + 1) v (nbrs adj v c.bag) hca c' hc'
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hd
  obtain ⟨path, plan, hp⟩ := IR_toPlans v _ hr
  have hsome : ((CT.introPlans v (nbrs adj v c.bag) (t.char c.bag)).find?
      (fun r => domCB (CT.norm r.2.2) c' && decide ((CT.norm r.2.2).maxEntry ≤ k + 1))).isSome = true :=
    List.find?_isSome.2 ⟨(path, plan, r), hp, by simp [domCB_iff.2 hdc, hk]⟩
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hsome
  have hmem := List.mem_of_find?_eq_some hr0
  have hpred := List.find?_some hr0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨hdom0, hk0⟩ := hpred
  obtain ⟨p1, p2⟩ := applyPlan_spec hg hs h hmem hk0
  refine ⟨_, ?_, p1, DomC.trans p2 (domCB_iff.1 hdom0)⟩
  unfold realIntro
  rw [hr0]; rfl

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.TablesSound` -/

section

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- The empty tree is a partial decomposition of the leaf. -/
theorem ptd_leaf (adj : Adj) (k : ℕ) : PTD adj .leaf k (.node ∅ []) := by
  refine ⟨⟨rfl, fun u v _ hu _ => absurd hu (by simp [NT.under]), by simp [RT.Conn, RT.ConnL]⟩, ?_⟩
  intro X hX
  simp [RT.bags, RT.bagsL] at hX
  simp [hX]

theorem tables_sound {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) :
    ∀ {nt : NT}, nt.Good adj → nt.under ⊆ W → ∀ c ∈ tables adj k nt,
    ∃ t, PTD adj nt k t ∧ DomC (t.char nt.bag) c
  | .leaf, _, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    refine ⟨.node ∅ [], ptd_leaf adj k, ?_⟩
    have := char_leaf (adj := adj) (k := k) (.node ∅ []) (ptd_leaf adj k)
    simp only [NT.bag]
    rw [this]
    exact CT.DomC.refl _
  | .forget x c, hg, hW, q, hq => by
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    obtain ⟨t, ht, hd⟩ := tables_sound hs hg.2 hW q0 hq0
    refine ⟨t, ht, ?_⟩
    simp only [NT.bag]
    rw [char_forget c.bag x t ht.1.conn]
    exact forgetC_mono x hd
  | .join a b, hg, hW, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
    have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨ca, hca, cb, hcb, hq⟩ := hq
    obtain ⟨ta, hta, hda⟩ := tables_sound hs hga hWa ca hca
    obtain ⟨tb, htb, hdb⟩ := tables_sound hs hgb hWb cb hcb
    rw [← hab] at hdb
    obtain ⟨d, hd, hdq⟩ := joinC_mono (k + 1) hda hdb q hq
    obtain ⟨t, ht, hdt⟩ := realize_join hg hta htb hd
    exact ⟨t, ht, hdt.trans hdq⟩
  | .intro v c, hg, hW, q, hq => by
    have hgc := hg.2.2.2
    have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
    have hvW : v ∈ W := hW (Finset.mem_insert_self _ _)
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨q0, hq0, hq⟩ := hq
    obtain ⟨t, ht, hd⟩ := tables_sound hs hgc hWc q0 hq0
    obtain ⟨d, hd', hdq⟩ := introC_mono (k + 1) v (nbrs adj v c.bag) hd q hq
    have hsym : ∀ u ∈ c.under, adj u v = true → adj v u = true := by
      intro u hu h
      rw [← hs u (hWc hu) v hvW]; exact h
    obtain ⟨t', ht', hdt⟩ := realize_intro hg hsym ht hd'
    exact ⟨t', ht', hdt.trans hdq⟩

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.Extract` -/

section

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem findSome_exists {α β : Type} {l : List α} {f : α → Option β} {x : α} (hx : x ∈ l) {t : β}
    (hf : f x = some t) : ∃ t', l.findSome? f = some t' := by
  have : (l.findSome? f).isSome = true := List.findSome?_isSome_iff.2 ⟨x, hx, by simp [hf]⟩
  exact Option.isSome_iff_exists.1 this

theorem findSome_sound {α β : Type} {l : List α} {f : α → Option β} {t : β} (h : l.findSome? f = some t) :
    ∃ x ∈ l, f x = some t := by
  obtain ⟨l₁, a, l₂, rfl, ha, -⟩ := List.findSome?_eq_some_iff.1 h
  exact ⟨a, by simp, ha⟩

theorem extract_all {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) :
    ∀ {nt : NT}, nt.Good adj → nt.under ⊆ W → ∀ c ∈ tables adj k nt,
    (∃ t, extract adj k nt c = some t) ∧
      ∀ t, extract adj k nt c = some t → PTD adj nt k t ∧ DomC (t.char nt.bag) c
  | .leaf, _, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    refine ⟨⟨_, rfl⟩, ?_⟩
    intro t ht
    simp only [extract, Option.some.injEq] at ht
    subst ht
    refine ⟨ptd_leaf adj k, ?_⟩
    have := char_leaf (adj := adj) (k := k) (.node ∅ []) (ptd_leaf adj k)
    simp only [NT.bag]
    rw [this]
    exact CT.DomC.refl _
  | .forget x c, hg, hW, q, hq => by
    have hmem := hq
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hmem
    obtain ⟨q0, hq0, hq0e⟩ := hmem
    have key : ∀ q1 t0, PTD adj c k t0 → DomC (t0.char c.bag) q1 → CT.forgetC x q1 = q →
        PTD adj (.forget x c) k t0 ∧ DomC (t0.char (NT.forget x c).bag) q := by
      intro q1 t0 ht0 hd he
      refine ⟨ht0, ?_⟩
      simp only [NT.bag]
      rw [char_forget c.bag x t0 ht0.1.conn, ← he]
      exact forgetC_mono x hd
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨t0, ht0⟩, -⟩ := extract_all hs hg.2 hW q0 hq0
      refine findSome_exists (x := q0) hq0 (t := t0) ?_
      simp [hq0e, ht0]
    · intro t ht
      simp only [extract] at ht
      obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
      by_cases he : CT.forgetC x q1 = q
      · simp only [he, if_true] at hf
        obtain ⟨-, hsp⟩ := extract_all hs hg.2 hW q1 hq1
        obtain ⟨h1, h2⟩ := hsp t hf
        exact key q1 t h1 h2 he
      · simp [he] at hf
  | .join a b, hg, hW, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
    have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
    have hmem := hq
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hmem
    obtain ⟨ca, hca, cb, hcb, hq'⟩ := hmem
    -- the step, for any pair of entries
    have step : ∀ ca cb ta tb, ca ∈ tables adj k a → cb ∈ tables adj k b → PTD adj a k ta →
        DomC (ta.char a.bag) ca → PTD adj b k tb → DomC (tb.char b.bag) cb → q ∈ CT.joinC (k + 1) ca cb →
        ∃ t, realJoin (k + 1) a.bag ta tb q = some t ∧ PTD adj (.join a b) k t ∧
          DomC (t.char (NT.join a b).bag) q := by
      intro ca cb ta tb _ _ hta hda htb hdb hqq
      rw [← hab] at hdb
      exact realJoin_spec hg hta htb hda hdb hqq
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨ta, hta⟩, -⟩ := extract_all hs hga hWa ca hca
      obtain ⟨⟨tb, htb⟩, -⟩ := extract_all hs hgb hWb cb hcb
      obtain ⟨-, hspa⟩ := extract_all hs hga hWa ca hca
      obtain ⟨-, hspb⟩ := extract_all hs hgb hWb cb hcb
      obtain ⟨pa, da⟩ := hspa ta hta
      obtain ⟨pb, db⟩ := hspb tb htb
      obtain ⟨t, ht, -⟩ := step ca cb ta tb hca hcb pa da pb db hq'
      have inner : ∃ t', (tables adj k b).findSome? (fun cb => if q ∈ CT.joinC (k + 1) ca cb then
          (extract adj k a ca).bind (fun ta => (extract adj k b cb).bind (fun tb =>
            realJoin (k + 1) a.bag ta tb q)) else none) = some t' := by
        refine findSome_exists (x := cb) hcb (t := t) ?_
        simp [hq', hta, htb, ht]
      obtain ⟨t', ht'⟩ := inner
      refine findSome_exists (x := ca) hca (t := t') ?_
      simpa [extract] using ht'
    · intro t ht
      simp only [extract] at ht
      obtain ⟨ca1, hca1, hf⟩ := findSome_sound ht
      obtain ⟨cb1, hcb1, hf'⟩ := findSome_sound hf
      by_cases he : q ∈ CT.joinC (k + 1) ca1 cb1
      · simp only [he, if_true] at hf'
        obtain ⟨-, hspa⟩ := extract_all hs hga hWa ca1 hca1
        obtain ⟨-, hspb⟩ := extract_all hs hgb hWb cb1 hcb1
        rcases hea : extract adj k a ca1 with _ | ta
        · simp [hea] at hf'
        rcases heb : extract adj k b cb1 with _ | tb
        · simp [hea, heb] at hf'
        simp only [hea, heb, Option.bind_some] at hf'
        obtain ⟨pa, da⟩ := hspa ta hea
        obtain ⟨pb, db⟩ := hspb tb heb
        obtain ⟨t2, ht2, h1, h2⟩ := step ca1 cb1 ta tb hca1 hcb1 pa da pb db he
        rw [ht2] at hf'
        cases hf'
        exact ⟨h1, h2⟩
      · simp [he] at hf'
  | .intro v c, hg, hW, q, hq => by
    have hgc := hg.2.2.2
    have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
    have hvW : v ∈ W := hW (Finset.mem_insert_self _ _)
    have hsym : ∀ u ∈ c.under, adj u v = true → adj v u = true := by
      intro u hu h
      rw [← hs u (hWc hu) v hvW]; exact h
    have hmem := hq
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hmem
    obtain ⟨q0, hq0, hq'⟩ := hmem
    have step : ∀ q0 t0, q0 ∈ tables adj k c → PTD adj c k t0 → DomC (t0.char c.bag) q0 →
        q ∈ CT.introC (k + 1) v (nbrs adj v c.bag) q0 →
        ∃ t, realIntro (k + 1) v (nbrs adj v c.bag) c.bag t0 q = some t ∧ PTD adj (.intro v c) k t ∧
          DomC (t.char (NT.intro v c).bag) q := by
      intro q0 t0 _ ht0 hd hqq
      exact realIntro_spec hg hsym ht0 hd hqq
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨t0, ht0⟩, hsp⟩ := extract_all hs hgc hWc q0 hq0
      obtain ⟨p0, d0⟩ := hsp t0 ht0
      obtain ⟨t, ht, -⟩ := step q0 t0 hq0 p0 d0 hq'
      refine findSome_exists (x := q0) hq0 (t := t) ?_
      simp [hq', ht0, ht]
    · intro t ht
      simp only [extract] at ht
      obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
      by_cases he : q ∈ CT.introC (k + 1) v (nbrs adj v c.bag) q1
      · simp only [he, if_true] at hf
        obtain ⟨-, hsp⟩ := extract_all hs hgc hWc q1 hq1
        rcases hea : extract adj k c q1 with _ | t0
        · simp [hea] at hf
        simp only [hea, Option.bind_some] at hf
        obtain ⟨p0, d0⟩ := hsp t0 hea
        obtain ⟨t2, ht2, h1, h2⟩ := step q1 t0 hq1 p0 d0 he
        rw [ht2] at hf
        cases hf
        exact ⟨h1, h2⟩
      · simp [he] at hf

end Lax689794Proofs.Chars

end

end SourceModule42

-- Lax689794Proofs.Chars.TablesJoin
section SourceModule43

/-!
# `joinC` preserves well-formedness (work package C6a, part 1)

`joinC_wf : Wf B kmax a → Wf B kmax b → c ∈ joinC kmax a b → Wf B kmax c`.

The shape of a join option is the shape of `a` (labels, vertex sets, leaf-ness are unchanged; only the run sequences
change), so `Good`/`Conn` transport along the relation `JR`; the run sequences are `τ` of ring sums minus `|S|`.
-/

set_option linter.unusedVariables false

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

namespace CT

/-! ## ring sums -/

theorem pathSums_prop : ∀ (n : ℕ) (a b c : List ℕ), a.length + b.length = n → c ∈ pathSums a b →
    c ≠ [] ∧ ∀ e ∈ c, ∃ x ∈ a, ∃ y ∈ b, e = x + y := by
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
        simp only [List.length_cons] at hn
        rcases mem_pathSums_cons_cons.mp hc with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, rfl⟩
        · refine ⟨by simp, ?_⟩
          intro e he
          simp at he; subst he
          exact ⟨x, by simp, y, by simp, rfl⟩
        · refine ⟨by simp, ?_⟩
          intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨x, by simp, y, by simp, rfl⟩
          · rcases hp with hp | hp | hp
            · obtain ⟨-, h⟩ := ih (a.length + (y :: b).length) (by simp only [List.length_cons]; omega) a (y :: b) p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', by simp [hx'], y', hy', rfl⟩
            · obtain ⟨-, h⟩ := ih ((x :: a).length + b.length) (by simp only [List.length_cons]; omega) (x :: a) b p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', hx', y', by simp [hy'], rfl⟩
            · obtain ⟨-, h⟩ := ih (a.length + b.length) (by omega) a b p rfl hp
              obtain ⟨x', hx', y', hy', rfl⟩ := h e he
              exact ⟨x', by simp [hx'], y', by simp [hy'], rfl⟩

theorem pathSums_single {x y : ℕ} {c : List ℕ} (h : c ∈ pathSums [x] [y]) : c = [x + y] := by
  rcases mem_pathSums_cons_cons.mp h with ⟨-, -, rfl⟩ | ⟨p, hp, rfl⟩
  · rfl
  · simp at hp

/-- The typical ring sums: non-empty, typical, entries are sums; singletons give a singleton. -/
theorem ringTyp_prop {a b d : List ℕ} (hd : d ∈ ringTyp a b) :
    d ≠ [] ∧ typical d = d ∧ (∀ e ∈ d, ∃ x ∈ a, ∃ y ∈ b, e = x + y) ∧
      (∀ x y, a = [x] → b = [y] → d = [x + y]) := by
  unfold ringTyp at hd
  rw [Finset.mem_image] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  obtain ⟨hne, hsum⟩ := pathSums_prop _ a b p rfl hp
  refine ⟨typical_ne_nil hne, typical_typical p, ?_, ?_⟩
  · intro e he; exact hsum e (mem_of_mem_typical he)
  · rintro x y rfl rfl
    rw [pathSums_single hp, typical_singleton]

/-! ## the shape relation -/

/-- `c` has the shape of `k`: same label, same vertices, leaf iff leaf. -/
def JR (k c : CT) : Prop := c.S = k.S ∧ verts c = verts k ∧ (c.kids = [] ↔ k.kids = [])

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right t b hb
      exact ⟨a, by simp [ha], hr⟩

theorem forall₂_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    (hR : ∀ a b a' b', R a a' → R b b' → P a b → P' a' b') :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.Pairwise P → l'.Pairwise P'
  | _, _, .nil, _ => List.Pairwise.nil
  | _, _, .cons (a := a) (b := a') h t, hp => by
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun y' hy' => ?_, forall₂_pairwise hR t hp.2⟩
    obtain ⟨y, hy, hry⟩ := forall₂_mem_right t y' hy'
    exact hR _ _ _ _ h hry (hp.1 y hy)

theorem key_of_JR (S : Finset ℕ) {k c : CT} (h : JR k c) : key S c = key S k := by
  unfold key; rw [h.2.1]

theorem kidsConn_transport {S : Finset ℕ} {ks kk : List CT} (hF : List.Forall₂ JR ks kk) (hc : ConnL kk)
    (h : KidsConn S ks) : KidsConn S kk := by
  refine ⟨hc, ?_, ?_⟩
  · intro c hcm u hu huc
    obtain ⟨k, hk, hr⟩ := forall₂_mem_right hF c hcm
    rw [hr.2.1] at huc
    rw [hr.1]
    exact h.2.1 k hk u hu huc
  · refine forall₂_pairwise ?_ hF h.2.2
    intro a b a' b' ha hb hab u hu1 hu2
    rw [ha.2.1] at hu1; rw [hb.2.1] at hu2
    exact hab u hu1 hu2

theorem vertsL_of_forall₂ {ks kk : List CT} (hF : List.Forall₂ JR ks kk) : vertsL kk = vertsL ks := by
  induction hF with
  | nil => rfl
  | cons h _ ih => rw [vertsL, vertsL, h.2.1, ih]

/-! ## the main induction -/

mutual
theorem joinC_aux_rec (B : Finset ℕ) (kmax : ℕ) : ∀ (a b c : CT), Good B a → Good B b → c ∈ joinC kmax a b →
    Good B c ∧ JR a c ∧ maxEntry c ≤ kmax ∧ (Conn a → Conn c)
  | node S y ks, node S' y' ks', c, ha, hb, hc => by
    rw [joinC] at hc
    split_ifs at hc with hcond
    · obtain ⟨rfl, hlen⟩ := hcond
      rw [List.mem_flatMap] at hc
      obtain ⟨kk, hkk, hc⟩ := hc
      rw [List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      rw [List.mem_filter, List.mem_dedup, List.mem_map] at hd
      obtain ⟨⟨d0, hd0, rfl⟩, hdk⟩ := hd
      rw [mem_ringTypList] at hd0
      obtain ⟨hGa1, hGa2, hGa3, hGa4, hGa5, hGa6, hGa7, hGa8, hGa9⟩ := ha
      obtain ⟨hGb1, hGb2, hGb3, hGb4, hGb5, hGb6, hGb7, hGb8, hGb9⟩ := hb
      obtain ⟨hne0, hty0, hsum0, hsing⟩ := ringTyp_prop hd0
      obtain ⟨hGK, hF, hbK, hCK⟩ := joinKids_aux_rec B kmax ks ks' kk hGa9 hGb9 hkk
      have hge : ∀ e ∈ d0, 2 * S.card ≤ e := by
        intro e he
        obtain ⟨x, hx, z, hz, rfl⟩ := hsum0 e he
        have := hGa4 x hx; have := hGb4 z hz; omega
      have hlenkk : kk.length = ks.length := (hF.length_eq).symm
      refine ⟨⟨hGa1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGK⟩, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
      · rw [typical_map_sub d0 S.card (fun e he => by have := hge e he; omega), hty0]
      · simpa using hne0
      · intro e he
        rw [List.mem_map] at he
        obtain ⟨z, hz, rfl⟩ := he
        have := hge z hz; omega
      · intro hkk0
        have hks0 : ks = [] := List.length_eq_zero_iff.1 (by rw [← hlenkk, hkk0]; rfl)
        have hks0' : ks' = [] := List.length_eq_zero_iff.1 (by rw [← hlen, hks0]; rfl)
        have h1 := hGa5 hks0
        have h2 := hGb5 hks0'
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
        obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 h2
        rw [hsing x z rfl rfl]
        simp
      · intro k hk hkl
        obtain ⟨k0, hk0, hr⟩ := forall₂_mem_right hF k hk
        rw [hr.1]
        exact hGa6 k0 hk0 (hr.2.2.1 hkl)
      · intro k hkk
        obtain ⟨k0, l, hr, hl, rfl⟩ := List.forall₂_cons_right_iff.1 (hkk ▸ hF)
        rw [hr.1]
        exact hGa7 k0 (by rw [List.forall₂_nil_right_iff.1 hl])
      · exact forall₂_pairwise (P := fun a b => key S a < key S b) (fun a b a' b' ha hb h => by
          rw [key_of_JR S ha, key_of_JR S hb]; exact h) hF hGa8
      · rw [verts, verts, vertsL_of_forall₂ hF]
      · show kk = [] ↔ ks = []
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlenkk]
      · rw [maxEntry_le_iff]
        refine ⟨?_, hbK⟩
        intro e he
        rw [List.mem_map] at he
        obtain ⟨z, hz, rfl⟩ := he
        have := List.all_eq_true.1 hdk (z - S.card) (List.mem_map.2 ⟨z, hz, rfl⟩)
        simpa using this
      · intro hcn
        exact kidsConn_transport hF (hCK hcn.1) hcn
    · simp at hc
theorem joinKids_aux_rec (B : Finset ℕ) (kmax : ℕ) : ∀ (ks ks' kk : List CT), GoodL B ks → GoodL B ks' →
    kk ∈ joinKids kmax ks ks' →
    GoodL B kk ∧ List.Forall₂ JR ks kk ∧ (∀ k ∈ kk, maxEntry k ≤ kmax) ∧ (ConnL ks → ConnL kk)
  | [], [], kk, _, _, h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h
    exact ⟨trivial, List.Forall₂.nil, by simp, fun _ => trivial⟩
  | [], _ :: _, kk, _, _, h => by simp [joinKids] at h
  | _ :: _, [], kk, _, _, h => by simp [joinKids] at h
  | k :: ks, k' :: ks', kk, ha, hb, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, l, hl, rfl⟩ := h
    obtain ⟨hg1, hj1, hm1, hcn1⟩ := joinC_aux_rec B kmax k k' c ha.1 hb.1 hc
    obtain ⟨hg2, hj2, hm2, hcn2⟩ := joinKids_aux_rec B kmax ks ks' l ha.2 hb.2 hl
    refine ⟨⟨hg1, hg2⟩, List.Forall₂.cons hj1 hj2, ?_, fun hcn => ⟨hcn1 hcn.1, hcn2 hcn.2⟩⟩
    intro k'' hk''
    rcases List.mem_cons.1 hk'' with rfl | hk''
    · exact hm1
    · exact hm2 _ hk''
end

theorem joinC_aux_pair : (type_of% @joinC_aux_rec) ∧ (type_of% @joinKids_aux_rec) :=
  ⟨@joinC_aux_rec, @joinKids_aux_rec⟩

theorem joinC_aux : type_of% @joinC_aux_rec := joinC_aux_pair.1

/-- **`joinC` preserves well-formedness.** -/
theorem joinC_wf {B : Finset ℕ} {kmax : ℕ} {a b c : CT} (ha : Wf B kmax a) (hb : Wf B kmax b)
    (hc : c ∈ joinC kmax a b) : Wf B kmax c := by
  obtain ⟨g, j, m, cn⟩ := joinC_aux B kmax a b c ha.good hb.good hc
  exact ⟨j.2.1.trans ha.verts_eq, g, cn ha.conn, m⟩

end CT

end Lax689794Proofs.Chars

end SourceModule43

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

instance : ToVal Bool := ⟨fun b => .nat (if b then 1 else 0), by
  intro a b h
  cases a <;> cases b <;> simp_all⟩

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

@[simp] theorem toVal_bool (b : Bool) : toVal b = Val.nat (if b then 1 else 0) := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

@[simp] theorem toVal_pair (a : α) (b : β) : toVal (a, b) = Val.cons (toVal a) (toVal b) := by rfl

@[simp] theorem toVal_none : toVal (none : Option α) = Val.nat 0 := by rfl

theorem toVal_finset (S : Finset ℕ) : toVal S = toVal (S.sort (· ≤ ·)) := rfl

@[simp] theorem toVal_empty_finset : toVal (∅ : Finset ℕ) = Val.nat 0 := by
  rw [toVal_finset]; simp

end simps

/-! ### sizes and maximal naturals -/

theorem Val.size_pos (v : Val) : 0 < v.size := by cases v <;> simp [Val.size]

section sizes

variable {α β : Type} [ToVal α] [ToVal β]

theorem sz_pos (a : α) : 0 < sz a := Val.size_pos _

@[simp] theorem sz_nat (n : ℕ) : sz n = 1 := by rfl

@[simp] theorem sz_nil : sz ([] : List α) = 1 := by rfl

theorem sz_cons (a : α) (l : List α) : sz (a :: l) = sz a + sz l + 1 := rfl

/-- size of a list: one terminal cell, plus one cons cell and the element size per element. -/
theorem sz_list (l : List α) : sz l = 1 + l.length + (l.map sz).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sz_cons, ih, List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_list_nat (l : List ℕ) : sz l = 2 * l.length + 1 := by
  rw [sz_list]
  have : (l.map sz).sum = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  omega

theorem length_le_sz (l : List α) : l.length ≤ sz l := by rw [sz_list]; omega

theorem sz_le_of_mem {a : α} {l : List α} (h : a ∈ l) : sz a ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sz_append (l₁ l₂ : List α) : sz (l₁ ++ l₂) + 1 = sz l₁ + sz l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, sz_cons]; omega

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

@[simp] theorem mx_nat (n : ℕ) : mx n = n := by rfl

@[simp] theorem mx_nil : mx ([] : List α) = 0 := by rfl

theorem mx_cons (a : α) (l : List α) : mx (a :: l) = max (mx a) (mx l) := rfl

theorem mx_list_le {l : List α} {M : ℕ} : mx l ≤ M ↔ ∀ a ∈ l, mx a ≤ M := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mx_cons, ih]

theorem mx_finset_le {S : Finset ℕ} {M : ℕ} : mx S ≤ M ↔ ∀ a ∈ S, a ≤ M := by
  have : mx S = mx (S.sort (· ≤ ·)) := rfl
  rw [this, mx_list_le]; simp

end sizes

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Fun.Kit
section SourceModule46

/-! ### `Lax689794Proofs.Fun.Meta` -/

section

/-!
# meta-theory of `Ev` / `EvL` / `Runs`

* determinism (value and cost),
* weakening in the bound `B` and in the function table `Δ` (`Δ ⊑ Δ'`),
* environment extension,
* `EvLe` (evaluation within a cost *bound*) and its constructor lemmas — the working interface of `ev_step`,
* congruence of `Runs` (`Runs.mono`, `Runs.mono_B`, `Runs.bind`, …).
-/

namespace Lax689794Proofs.Fun



theorem Ext.trans {Δ₁ Δ₂ Δ₃ : ℕ → Option Tm} (h₁ : Δ₁ ⊑ Δ₂) (h₂ : Δ₂ ⊑ Δ₃) : Δ₁ ⊑ Δ₃ :=
  fun f b h => h₂ f b (h₁ f b h)

theorem Ext.layer {base : ℕ → Option Tm} {lo : ℕ} (tbl : ℕ → Option Tm) (h : ∀ f b, base f = some b → f < lo) :
    base ⊑ layerΔ base lo tbl := by
  intro f b hf
  have := h f b hf
  simp [layerΔ, Nat.not_le.mpr this, hf]

theorem layerΔ_ge {base : ℕ → Option Tm} {lo f : ℕ} (tbl : ℕ → Option Tm) (hf : lo ≤ f) :
    layerΔ base lo tbl f = tbl f := by simp [layerΔ, hf]

theorem lookupL_mem {es : List (ℕ × Tm)} {f : ℕ} {b : Tm} (h : lookupL es f = some b) : ∃ p ∈ es, p.1 = f := by
  induction es with
  | nil => simp [lookupL] at h
  | cons e es ih =>
    obtain ⟨i, t⟩ := e
    by_cases hi : i = f
    · exact ⟨(i, t), by simp, hi⟩
    · simp only [lookupL, hi, if_false] at h
      obtain ⟨p, hp, hpf⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpf⟩

theorem lookupL_lt {es : List (ℕ × Tm)} {size : ℕ} (hes : ∀ p ∈ es, p.1 < size) {f : ℕ} {b : Tm}
    (h : lookupL es f = some b) : f < size := by
  obtain ⟨p, hp, rfl⟩ := lookupL_mem h
  exact hes p hp

/-! ### weakening -/

/-! ### determinism -/

/-! ### environment extension -/

/-! ### evaluation within a cost bound -/

/-- `t` evaluates to `v` in at most `c` steps. -/
def EvLe (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, Ev Δ B ρ t v c'

/-- The argument list evaluates to `vs` in at most `c` steps. -/
def EvLL (Δ : ℕ → Option Tm) (B : ℕ) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ c' ≤ c, EvL Δ B ρ ts vs c'

theorem Ev.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ} (h : Ev Δ B ρ t v c) :
    EvLe Δ B ρ t v c := ⟨c, Nat.le_refl _, h⟩

theorem EvL.le {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {ts : List Tm} {vs : List Val} {c : ℕ}
    (h : EvL Δ B ρ ts vs c) : EvLL Δ B ρ ts vs c := ⟨c, Nat.le_refl _, h⟩

namespace EvLe

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem mono {t : Tm} {v : Val} {c c' : ℕ} (h : EvLe Δ B ρ t v c) (hc : c ≤ c') : EvLe Δ B ρ t v c' := by
  obtain ⟨d, hd, e⟩ := h; exact ⟨d, Nat.le_trans hd hc, e⟩

theorem lit {n : ℕ} {v : Val} (h : n < B) (hv : v = .nat n) : EvLe Δ B ρ (.lit n) v 1 := hv ▸ (Ev.lit h).le

theorem var {i : ℕ} {v : Val} (h : ρ[i]? = some v) : EvLe Δ B ρ (.var i) v 1 := (Ev.var h).le

theorem add {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m + n < B) (hv : v = .nat (m + n)) :
    EvLe Δ B ρ (.add a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .add e₁ e₂ hm⟩

theorem sub {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (m - n)) :
    EvLe Δ B ρ (.sub a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .sub e₁ e₂⟩

theorem mul {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hm : m * n < B) (hv : v = .nat (m * n)) :
    EvLe Δ B ρ (.mul a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .mul e₁ e₂ hm⟩

theorem lt {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m < n then 1 else 0)) :
    EvLe Δ B ρ (.lt a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .lt e₁ e₂⟩

theorem eq {a b : Tm} {m n c₁ c₂ : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat m) c₁)
    (hb : EvLe Δ B ρ b (.nat n) c₂) (hv : v = .nat (if m = n then 1 else 0)) :
    EvLe Δ B ρ (.eq a b) v (c₁ + c₂ + 1) := by
  subst hv
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .eq e₁ e₂⟩

theorem cons {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B ρ b v c₂) :
    EvLe Δ B ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .cons e₁ e₂⟩

theorem fst {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.fst a) u (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .fst e⟩

theorem snd {a : Tm} {u v : Val} {c : ℕ} (ha : EvLe Δ B ρ a (.cons u v) c) :
    EvLe Δ B ρ (.snd a) v (c + 1) := by
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .snd e⟩

theorem isNatT {a : Tm} {n c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.nat n) c) (hv : v = .nat 1) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatT e⟩

theorem isNatF {a : Tm} {u w : Val} {c : ℕ} {v : Val} (ha : EvLe Δ B ρ a (.cons u w) c) (hv : v = .nat 0) :
    EvLe Δ B ρ (.isNat a) v (c + 1) := by
  subst hv
  obtain ⟨d, h, e⟩ := ha; exact ⟨d + 1, by omega, .isNatF e⟩

theorem iteT {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n ≠ 0)
    (ht : EvLe Δ B ρ t v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := ht
  exact ⟨d₁ + d₂ + 1, by omega, .iteT e₁ hn e₂⟩

theorem iteF {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hc : EvLe Δ B ρ cnd (.nat n) c₁) (hn : n = 0)
    (he : EvLe Δ B ρ e v c₂) : EvLe Δ B ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  subst hn
  obtain ⟨d₁, h₁, e₁⟩ := hc; obtain ⟨d₂, h₂, e₂⟩ := he
  exact ⟨d₁ + d₂ + 1, by omega, .iteF e₁ e₂⟩

theorem letE {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : EvLe Δ B ρ a u c₁) (hb : EvLe Δ B (u :: ρ) b v c₂) :
    EvLe Δ B ρ (.letE a b) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := ha; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .letE e₁ e₂⟩

theorem call {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ}
    (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body) (hb : EvLe Δ B vs body v c₂) :
    EvLe Δ B ρ (.call f args) v (c₁ + c₂ + 1) := by
  obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₁ + d₂ + 1, by omega, .call e₁ hf e₂⟩

theorem callv {ft : Tm} {f : ℕ} {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ}
    (hft : EvLe Δ B ρ ft (.nat f) c₀) (hargs : EvLL Δ B ρ args vs c₁) (hf : Δ f = some body)
    (hb : EvLe Δ B vs body v c₂) : EvLe Δ B ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  obtain ⟨d₀, h₀, e₀⟩ := hft; obtain ⟨d₁, h₁, e₁⟩ := hargs; obtain ⟨d₂, h₂, e₂⟩ := hb
  exact ⟨d₀ + d₁ + d₂ + 1, by omega, .callv e₀ e₁ hf e₂⟩

end EvLe

namespace EvLL

variable {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val}

theorem nil : EvLL Δ B ρ [] [] 0 := EvL.nil.le

theorem cons {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ} (ht : EvLe Δ B ρ t v c₁)
    (hts : EvLL Δ B ρ ts vs c₂) : EvLL Δ B ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  obtain ⟨d₁, h₁, e₁⟩ := ht; obtain ⟨d₂, h₂, e₂⟩ := hts
  exact ⟨d₁ + d₂, by omega, .cons e₁ e₂⟩

end EvLL

/-! ### `Runs` -/

namespace Runs

variable {Δ : ℕ → Option Tm} {B f : ℕ} {xs : List Val} {y : Val} {c : ℕ}

theorem mk {body : Tm} (hf : Δ f = some body) (h : EvLe Δ B xs body y c) : Runs Δ B f xs y c :=
  ⟨body, hf, h⟩

theorem mono {c' : ℕ} (h : Runs Δ B f xs y c) (hc : c ≤ c') : Runs Δ B f xs y c' := by
  obtain ⟨b, hb, d, hd, e⟩ := h; exact ⟨b, hb, d, Nat.le_trans hd hc, e⟩

/-- the call of a function inside a term. -/
theorem evle {ρ : List Val} {args : List Tm} {c₁ : ℕ} (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.call f args) y (c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.call hargs hb h

theorem evle_v {ρ : List Val} {ft : Tm} {args : List Tm} {c₀ c₁ : ℕ} (hft : EvLe Δ B ρ ft (.nat f) c₀)
    (hargs : EvLL Δ B ρ args xs c₁) (h : Runs Δ B f xs y c) :
    EvLe Δ B ρ (.callv ft args) y (c₀ + c₁ + c + 1) := by
  obtain ⟨b, hb, h⟩ := h; exact EvLe.callv hft hargs hb h

end Runs

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Kit` -/

/-!
# The `ev_*` tactic kit

Goals of the form `EvLe Δ B ρ t v c` (term `t` evaluates to `v` within cost `c`) are discharged by

* `ev_start` : replaces the cost bound `c` by a metavariable (the exact cost, assembled bottom-up) and leaves
  the side goal `?c ≤ c` **last** (close it with `omega`/`nlinarith` after everything else);
* `ev_step`  : one construct — `lit var add sub mul lt eq cons fst snd isNat(T/F) ite(T/F) letE`, and argument lists;
* `ev_run`   : `repeat' ev_step`, leaving only side goals (`n < B`, `ρ[i]? = some v`, `n ≠ 0`, …);
* `ev_side`  : closes the standard side goals (`rfl`, `simp`, `omega`, `decide`);
* `ev_call h`, `ev_callv h` : a call of a function whose behaviour is a `Runs` fact `h`.

`ite` needs the branch: `ev_iteT` / `ev_iteF`.
-/

end SourceModule46

-- Lax689794Proofs.Fun.Lib1
section SourceModule47

/-!
# F1, layer 1: first-order list combinators as F-functions

Function ids `0 … 63` are reserved for the library (layer 1: `0 … 31`).  Every function is a `Tm` body over the
argument list (de Bruijn: `var 0` is the first argument).  Lemmas are stated for every table `Δ` extending
`Lib1.Δ` (`Lib1.Δ ⊑ Δ`).  Costs are upper bounds on the number of constructs evaluated by the *body*
(the `Runs` convention).  Naturals produced must be `< B`; the hypotheses say how large `B` must be.
-/

namespace Lax689794Proofs.Fun

namespace Lib1

open ToVal

/-- The layer-1 function table. -/
def Δ : ℕ → Option Tm := fun f =>
  match f with
  | 0 => some appendTm | 1 => some lengthTm | 2 => some nthTm | 3 => some takeTm | 4 => some dropTm
  | 5 => some mapTm | 6 => some filterTm | 7 => some foldlTm | 8 => some flatMapTm | 9 => some anyTm
  | 10 => some allTm | 11 => some rangeAuxTm | 12 => some rangeTm | 13 => some zipTm | 14 => some eqVTm
  | 15 => some memTm | 16 => some minTm | 17 => some maxTm
  | _ => none

/-- the layer occupies exactly the ids below `size`. -/
abbrev size : ℕ := 18

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 18 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ; split <;> first | rfl | omega
  rw [this] at h; cases h

variable {Δ' : ℕ → Option Tm}

theorem Δ_append : Δ fAppend = some appendTm := rfl

theorem Δ_nth : Δ fNth = some nthTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_filter : Δ fFilter = some filterTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

theorem Δ_eqV : Δ fEqV = some eqVTm := rfl

theorem Δ_mem : Δ fMem = some memTm := rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem append_runs (xs ys : List α) :
    Runs Δ' B fAppend [toVal xs, toVal ys] (toVal (xs ++ ys)) (10 * xs.length + 4) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ _ _ Δ_append) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs6167_9 ?hrun6167_9);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
       (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
       (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp; omega

theorem map_runs (fid : ℕ) (ctx : Val) (g : α → β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fMap [.nat fid, ctx, toVal l] (toVal (l.map g)) (20 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_map) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
       apply Runs.evle_v ?hft8204_7 ?hargs8204_7 ?hrun8204_7; (on_goal 6 => apply EvLe.var);
       (on_goal 5 => rfl); (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
       (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
       (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption);
       apply Runs.evle ?hargs8204_19 ?hrun8204_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
       (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => assumption))
    · simp; omega

theorem filter_runs (fid : ℕ) (ctx : Val) (p : α → Bool) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (p a)) (cf a)) :
    Runs Δ' B fFilter [.nat fid, ctx, toVal l] (toVal (l.filter p)) (24 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_filter) ?_
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp
    · simp only [hp] at h1
      simp only [List.filter_cons, hp, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft8950_7 ?hargs8950_7 ?hrun8950_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.cons; apply EvLe.fst;
         apply EvLe.var; (on_goal 3 => apply Runs.evle ?hargs8950_23 ?hrun8950_23);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp; omega
    · simp only [hp] at h1
      simp only [List.filter_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft9069_7 ?hargs9069_7 ?hrun9069_7; (on_goal 7 => apply EvLe.var);
         (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply Runs.evle ?hargs9069_20 ?hrun9069_20; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp; omega

theorem flatMap_runs (fid : ℕ) (ctx : Val) (g : α → List β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fFlatMap [.nat fid, ctx, toVal l] (toVal (l.flatMap g))
      ((l.map (fun a => cf a + 10 * (g a).length + 20)).sum + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := append_runs hΔ B (g a) (l.flatMap g)
    refine Runs.mk (hΔ _ _ Δ_flatMap) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs10712_6 ?hrun10712_6; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle_v ?hft10712_8 ?hargs10712_8 ?hrun10712_8);
       (on_goal 8 => apply EvLe.var); (on_goal 7 => rfl); (on_goal 6 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
       (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
       (on_goal 2 => apply Runs.evle ?hargs10712_21 ?hrun10712_21);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
       (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
       (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
       (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
    · simp; omega

/-- structural equality of values, for any Boolean `b` recording the answer. -/
theorem eqV_runs (hB : 1 < B) (u : Val) : ∀ (v : Val) (b : Bool), (b = true ↔ u = v) →
    Runs Δ' B fEqV [u, v] (toVal b) (30 * min u.size v.size) := by
  induction u with
  | nat m =>
    intro v b hb
    refine Runs.mk (hΔ _ _ Δ_eqV) ?_
    cases v with
    | nat n =>
      cases b with
      | true =>
        have : m = n := by simpa using hb.1 rfl
        subst this
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.eq; apply EvLe.var;
           (on_goal 2 => apply EvLe.var); rfl; rfl; simp)
        · simp [Val.size]
      | false =>
        have : m ≠ n := fun h => by simpa using hb.2 (by rw [h])
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.eq; apply EvLe.var;
           (on_goal 2 => apply EvLe.var); rfl; rfl; simp [ * ])
        · simp [Val.size]
    | cons c d =>
      cases b with
      | true => exact absurd (hb.1 rfl) (by simp)
      | false =>
        apply EvLe.mono
        · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
        · simp [Val.size]
  | cons a b iha ihb =>
    intro v bb hb
    refine Runs.mk (hΔ _ _ Δ_eqV) ?_
    cases v with
    | nat n =>
      cases bb with
      | true => exact absurd (hb.1 rfl) (by simp)
      | false =>
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · simp [Val.size]
    | cons c d =>
      classical
      by_cases hac : a = c
      · subst hac
        have h1 := iha a true (by simp)
        have h2 := ihb d bb (by simpa using hb)
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs14102_13 ?hrun14102_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply Runs.evle ?hargs14102_25 ?hrun14102_25; (on_goal 4 => apply EvLL.cons);
           (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
           (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · simp [Val.size]; omega
      · have hbb : bb = false := by
          cases bb
          · rfl
          · exact absurd (Val.cons.inj (hb.1 rfl)).1 hac
        subst hbb
        have h1 := iha c false (by simpa using hac)
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
           apply Runs.evle ?hargs14372_13 ?hrun14372_13; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
        · simp [Val.size]; omega

theorem eqV_runs_typed (hB : 1 < B) (a b : α) (bb : Bool) (hb : bb = true ↔ a = b) :
    Runs Δ' B fEqV [toVal a, toVal b] (toVal bb) (30 * min (sz a) (sz b)) :=
  eqV_runs hΔ B hB (toVal a) (toVal b) bb (by rw [hb]; exact ⟨fun h => h ▸ rfl, fun h => ToVal.inj h⟩)

theorem mem_runs (hB : 1 < B) (a : α) (l : List α) (b : Bool) (hb : b = true ↔ a ∈ l) :
    Runs Δ' B fMem [toVal a, toVal l] (toVal b) ((30 * sz a + 24) * (l.length + 1) + 8) := by
  induction l generalizing b with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_mem) ?_
    have : b = false := by cases b <;> simp_all
    subst this
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons x l ih =>
    refine Runs.mk (hΔ _ _ Δ_mem) ?_
    by_cases hax : a = x
    · subst hax
      have h1 := eqV_runs_typed hΔ B hB a a true (by simp)
      have : b = true := hb.2 (by simp)
      subst this
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs15307_7 ?hrun15307_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl)
      · simp only [List.length_cons]
        have := min_le_left (sz a) (sz a)
        nlinarith
    · have h1 := eqV_runs_typed hΔ B hB a x false (by simpa using hax)
      have ih := ih b (by simpa [hax] using hb)
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs15557_7 ?hrun15557_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl; apply Runs.evle ?hargs15557_18 ?hrun15557_18;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
         (on_goal 3 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]
        have := min_le_left (sz a) (sz x)
        nlinarith

end proofs

end Lib1

end Lax689794Proofs.Fun

end SourceModule47

-- Lax689794Proofs.Fun.Lib2
section SourceModule48

/-!
# F1, layer 2: `foldr`, `reverse`, `dedup`, insertion sort (= `List.mergeSort` on total preorders)

Ids `32 …`.  Extends `Lib1.Δ` through `layerΔ`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib2

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 32 => some foldrTm | 33 => some revAuxTm | 34 => some reverseTm | 35 => some dedupTm
  | 36 => some insTm | 37 => some isortTm | _ => none

/-- The layer-2 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib1.Δ 32 tbl

abbrev size : ℕ := 38

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 38 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have : ¬ 32 ≤ f → Lib1.Δ f = none := fun h32 => by omega
    by_cases h32 : 32 ≤ f
    · simp only [h32, if_true]; unfold tbl; split <;> first | rfl | omega
    · omega
  rw [this] at h; cases h

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib1.Δ_lt h; simp [Lib1.size] at this; omega)

theorem Δ_dedup : Δ fDedup = some dedupTm := by simp [Δ, layerΔ_ge tbl (show 32 ≤ fDedup by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem dedup_runs [DecidableEq α] (hB : 1 < B) (s : ℕ) : ∀ l : List α, (∀ a ∈ l, sz a ≤ s) →
    Runs Δ' B fDedup [toVal l] (toVal l.dedup) (60 * (s + 1) * (l.length + 1) ^ 2) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine Runs.mk (hΔ _ _ Δ_dedup) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp; nlinarith [Nat.zero_le s]
  | cons a l ih =>
    intro hs
    have ih := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have hsa := hs a (List.mem_cons_self ..)
    have hlen : (l.dedup).length ≤ l.length := (List.dedup_sublist l).length_le
    have hm : (30 * sz a + 24) * (l.dedup.length + 1) ≤ (30 * s + 24) * (l.length + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine Runs.mk (hΔ _ _ Δ_dedup) ?_
    by_cases ha : a ∈ l
    · have h2 := Lib1.mem_runs (Ext.trans ext1 hΔ) B hB a l.dedup true (by simp [ha])
      rw [List.dedup_cons_of_mem ha]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs8039_7 ?hrun8039_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply EvLe.iteT; apply Runs.evle ?hargs8039_15 ?hrun8039_15;
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.var; rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le (s * l.length), Nat.zero_le s, Nat.zero_le l.length]
    · have h2 := Lib1.mem_runs (Ext.trans ext1 hΔ) B hB a l.dedup false (by simp [ha])
      rw [List.dedup_cons_of_notMem ha]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs8321_7 ?hrun8321_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply EvLe.iteF; apply Runs.evle ?hargs8321_15 ?hrun8321_15;
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.cons; apply EvLe.fst;
         apply EvLe.var; (on_goal 3 => apply EvLe.var); rfl; rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le (s * l.length), Nat.zero_le s, Nat.zero_le l.length]

end proofs

end Lib2

end Lax689794Proofs.Fun

end SourceModule48

-- Lax689794Proofs.Fun.Lib4
section SourceModule49

/-! ### `Lax689794Proofs.Fun.Lib3` -/

section

/-!
# F1, layer 3: `Finset ℕ` as strictly sorted lists — membership, insert, erase, union, inter, diff, subset

Ids `48 …`.  The functions run on raw lists (`unionL`, …, no sortedness needed for the *cost*); on strictly sorted lists
they implement the `Finset` operations (`toVal (S ∪ T)` etc.).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib3

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 48 => some memSTm | 49 => some insertSTm | 50 => some eraseSTm | 51 => some unionSTm
  | 52 => some interSTm | 53 => some diffSTm | 54 => some subsetSTm | _ => none

/-- The layer-3 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib2.Δ 48 tbl

abbrev size : ℕ := 55

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 55 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h48 : 48 ≤ f := by omega
    simp only [h48, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib2.Δ_lt h; simp [Lib2.size] at this; omega)

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib2.ext1 ext2

theorem Δ_insertS : Δ fInsertS = some insertSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fInsertS by decide)]; rfl

theorem Δ_eraseS : Δ fEraseS = some eraseSTm := by simp [Δ, layerΔ_ge tbl (show 48 ≤ fEraseS by decide)]; rfl

/-! ### the list-level functions (same recursion as the F bodies) -/

/-- `a ∈ xs`, scanning a sorted list only up to the first element `≥ a`. -/
def memL (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if a < x then false else if a = x then true else memL a xs

def insertL (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: xs => if a < x then a :: x :: xs else if a = x then x :: xs else x :: insertL a xs

def eraseL (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if a < x then x :: xs else if a = x then xs else x :: eraseL a xs

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem insertL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal xs] (toVal (insertL a xs)) (40 * xs.length + 20) := by
  fun_induction insertL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.cons;
       apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_insertS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs9754_27 ?hrun9754_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

theorem eraseL_runs (a : ℕ) (xs : List ℕ) :
    Runs Δ' B fEraseS [toVal a, toVal xs] (toVal (eraseL a xs)) (40 * xs.length + 20) := by
  fun_induction eraseL a xs with
  | case1 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | case2 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.var; rfl)
    · simp
  | case3 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.iteT; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp; apply EvLe.snd; apply EvLe.var; rfl)
    · simp
  | case4 =>
    refine Runs.mk (hΔ _ _ Δ_eraseS) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.eq;
       apply EvLe.var; (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); rfl; rfl;
       rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply Runs.evle ?hargs10336_27 ?hrun10336_27);
       (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
       (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
       (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
    · simp only [List.length_cons]; omega

end proofs

theorem mem_insertL (a : ℕ) (xs : List ℕ) (b : ℕ) : b ∈ insertL a xs ↔ b = a ∨ b ∈ xs := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h => simp
  | case3 => simp
  | case4 x xs h1 h2 ih => simp [ih]; tauto

theorem sorted_insertL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) : (insertL a xs).Pairwise (· < ·) := by
  fun_induction insertL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, hx⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · have := hx'.1 b hb; omega
  | case3 => simpa using hx
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    have := ih hx'.2
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, this⟩
    have hb' : b = a ∨ b ∈ xs := (mem_insertL a xs b).mp hb
    rcases hb' with rfl | hb'
    · omega
    · exact hx'.1 b hb'

theorem eraseL_sublist (a : ℕ) (xs : List ℕ) : (eraseL a xs).Sublist xs := by
  fun_induction eraseL a xs with
  | case1 => simp
  | case2 x xs h => exact List.Sublist.refl _
  | case3 => exact List.sublist_cons_self _ _
  | case4 x xs h1 h2 ih => exact ih.cons_cons _

theorem mem_eraseL (a : ℕ) (xs : List ℕ) (hx : xs.Pairwise (· < ·)) (b : ℕ) :
    b ∈ eraseL a xs ↔ b ∈ xs ∧ b ≠ a := by
  fun_induction eraseL a xs with
  | case1 => simp
  | case2 x xs h =>
    have hx' := List.pairwise_cons.mp hx
    simp only [List.mem_cons]
    constructor
    · intro hb; refine ⟨hb, ?_⟩
      rcases hb with rfl | hb
      · omega
      · have := hx'.1 b hb; omega
    · exact fun h => h.1
  | case3 =>
    have hx' := List.pairwise_cons.mp hx
    simp only [List.mem_cons]
    constructor
    · intro hb; exact ⟨Or.inr hb, fun e => by subst e; exact absurd (hx'.1 _ hb) (lt_irrefl _)⟩
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
  | case4 x xs h1 h2 ih =>
    have hx' := List.pairwise_cons.mp hx
    rw [List.mem_cons, ih hx'.2, List.mem_cons]
    constructor
    · rintro (rfl | ⟨h, hne⟩)
      · exact ⟨Or.inl rfl, fun e => h2 e.symm⟩
      · exact ⟨Or.inr h, hne⟩
    · rintro ⟨h | h, hne⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hne⟩

/-! ### the `Finset` operations -/

theorem sorted_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have h2 := Finset.sort_nodup S (· ≤ ·)
  have := (List.pairwise_and_iff.mpr ⟨h1, List.nodup_iff_pairwise_ne.mp h2⟩)
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)

/-- a strictly sorted list with the members of `S` is the view of `S`. -/
theorem toVal_finset_of_sorted {S : Finset ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) (h : ∀ a, a ∈ S ↔ a ∈ l) :
    toVal S = toVal l := by
  have hS : S = l.toFinset := by ext a; simp [h]
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hs : S.sort (· ≤ ·) = l := by
    rw [hS]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp (fun h => le_of_lt h))
  rw [toVal_finset, hs]

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem insert_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fInsertS [toVal a, toVal S] (toVal (insert a S)) (40 * S.card + 20) := by
  have h := insertL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (insert a S) = toVal (insertL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted (sorted_insertL _ _ (sorted_sort S))
      (fun b => by simp [mem_insertL])
  rw [e]; exact h

theorem erase_runs (a : ℕ) (S : Finset ℕ) :
    Runs Δ' B fEraseS [toVal a, toVal S] (toVal (S.erase a)) (40 * S.card + 20) := by
  have h := eraseL_runs hΔ B a (S.sort (· ≤ ·))
  rw [Finset.length_sort] at h
  have e : toVal (S.erase a) = toVal (eraseL a (S.sort (· ≤ ·))) :=
    toVal_finset_of_sorted ((sorted_sort S).sublist (eraseL_sublist _ _))
      (fun b => by simp [mem_eraseL _ _ (sorted_sort S), and_comm])
  rw [e]; exact h

end proofs2

end Lib3

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.Lib4` -/

section

/-!
# F1, layer 4: `find?`, `findSome?`, `filterMap`, `sum`, `head?`, `toFinset`, `sublists`, `card`

Ids `64 …`.  `Option`: `none = nat 0`, `some a = cons (nat 1) (toVal a)`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace Lib4

open ToVal Lib1

def tbl : ℕ → Option Tm := fun f =>
  match f with
  | 64 => some findTm | 65 => some findSomeTm | 66 => some filterMapTm | 67 => some sumTm
  | 68 => some headTm | 69 => some toFinsetTm | 70 => some sublistsTm | 71 => some pairUpTm | _ => none

/-- The layer-4 table. -/
def Δ : ℕ → Option Tm := layerΔ Lib3.Δ 64 tbl

abbrev size : ℕ := 72

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 72 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h64 : 64 ≤ f := by omega
    simp only [h64, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := Lib3.Δ_lt h; simp [Lib3.size] at this; omega)

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib3.ext2 ext3

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib3.ext1 ext3

theorem Δ_findSome : Δ fFindSome = some findSomeTm := by simp [Δ, layerΔ_ge tbl (show 64 ≤ fFindSome by decide)]; rfl

end Lib4

end Lax689794Proofs.Fun

end

end SourceModule49

-- Lax689794Proofs.Fun.Lib
section SourceModule50

/-! ### `Lax689794Proofs.Fun.Embeds` -/

/-! ### `Fits` -/

/-! ### term-level embeddings -/

/-! ### `Lax689794Proofs.Fun.Lib` -/

section

/-!
# The F library as one table

`Lib.entries` is the library as a finite association list (ids `0 … 71`; **ids `0 … 127` are reserved for the
library**), `Lib.Δ = lookupL Lib.entries`.  Algorithm-specific functions use ids `≥ 128`:

    def eTbl : ℕ → Option Tm := …            -- ids ≥ 128 only
    def algΔ : ℕ → Option Tm := layerΔ Lib.Δ 128 eTbl       -- `Lib.Δ ⊑ algΔ`   (`Lib.ext_layer`)

Several owners: give each a disjoint id range and a table `eTbl₁, eTbl₂ : ℕ → Option Tm`; the assembly uses
`layerΔ Lib.Δ 128 (orElseΔ eTbl₁ eTbl₂)` and `Ext.layer_mono (Ext.orElse_left …)` /
`Ext.layer_mono (Ext.orElse_right …)` to see that it extends each owner's own `layerΔ Lib.Δ 128 eTbl_i`.
All library lemmas take `hΔ : Lib_i.Δ ⊑ Δ'`; `Lib.ext1 … Lib.ext4` turn `Lib.Δ ⊑ Δ'` into that.
-/

namespace Lax689794Proofs.Fun

namespace Lib

open Lib1 Lib2 Lib3 Lib4

theorem entries_lt : ∀ p ∈ entries, p.1 < reserved := by
  unfold entries; decide

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < reserved := lookupL_lt entries_lt h

/-- the layered tables of the individual files are all contained in the library table -/
theorem ext4 : Lib4.Δ ⊑ Δ := by
  intro f b h
  have hf : f < Lib4.size := Lib4.Δ_lt h
  have h72 : f < 72 := hf
  interval_cases f <;> first | (rw [← h]; rfl) | (exfalso; simp [Lib4.Δ, layerΔ, Lib3.Δ, Lib2.Δ, Lib1.Δ, Lib4.tbl, Lib3.tbl, Lib2.tbl] at h)

theorem ext3 : Lib3.Δ ⊑ Δ := Ext.trans Lib4.ext3 ext4

theorem ext2 : Lib2.Δ ⊑ Δ := Ext.trans Lib4.ext2 ext4

theorem ext1 : Lib1.Δ ⊑ Δ := Ext.trans Lib4.ext1 ext4

end Lib

end Lax689794Proofs.Fun

end

end SourceModule50

-- Lax689794Proofs.Fun.E1Seq
section SourceModule51

/-!
# E1 (layer A): the typical-sequence stack algorithm and `domB` as F-functions

Ids `128 …`.  `inR`, `allInR`, `cut`, `push`, `typical`, `domB` (the lattice-path recursion, exponential in the length
exactly as the Lean function).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1A

open ToVal Lib1 Lax689794Proofs.Seq

abbrev size : ℕ := 137

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 137 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h128 : 128 ≤ f := by omega
    simp only [h128, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

omit hΔ in
theorem length_cut_le : ∀ (t : List ℕ) (y : ℕ), (cut t y).length ≤ t.length
  | [], _ => by simp [cut]
  | x :: t, y => by
    unfold cut
    split_ifs with h1 h2
    · simp
    · simp
    · have := length_cut_le t y
      simp only [List.length_cons]; omega

end proofs

end E1A

end Lax689794Proofs.Fun

end SourceModule51

-- Lax689794Proofs.Size.Alph
section SourceModule52

/-!
# Size bounds (P1), part 1: counting trees by their number of runs

`CountCard` counts the well-formed characteristics via the bracket word `enc`; the count there uses the global bound
`count ≤ runBound |B|`.  Here the same injection is used with an arbitrary bound `m` on the number of runs and *no*
`Wf`/`Conn` hypothesis (only `Good B`, `maxEntry ≤ kmax`): the number of such trees is at most
`(2^{2b+2kmax+4})^{2m}` (`ncard_good_le`), and any duplicate-free list of them has at most `cbound b kmax m` elements.
This is what bounds `joinKids` (whose kids are *not* `Wf B`, but are `Good B`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem cbound_mono {b b' k k' m m' : ℕ} (hb : b ≤ b') (hk : k ≤ k') (hm : m ≤ m') :
    cbound b k m ≤ cbound b' k' m' := by
  unfold cbound
  apply Nat.pow_le_pow_right (by norm_num)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem charBound_eq_cbound (b kmax : ℕ) : charBound b kmax = cbound b kmax (runBound b) := by
  unfold charBound cbound runBound
  congr 1
  ring

/-! ## list-length helpers -/

theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x ∈ l, (f x).length ≤ n) :
    (l.flatMap f).length ≤ l.length * n := by
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul (l.map fun a => (f a).length) n (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa using this

theorem length_flatMap_eq {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x ∈ l, (f x).length = n) :
    (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap]
  have : l.map (fun a => (f a).length) = l.map (fun _ => n) := List.map_congr_left h
  rw [this]
  simp

end Lax689794Proofs.Chars

end SourceModule52

-- Lax689794Proofs.Size.Join
section SourceModule53

/-!
# Size bounds (P1), part 2: `joinC`, `joinKids`, `ringTypList`

* `joinC_nodup`  (unconditional): `joinC` produces a duplicate-free list; `joinKids` too;
* `joinC_count`  : every result of `joinC a b` has the shape (number of runs) of `a`;
* `joinC_length_le_good` : for `Good B a`, `Good B b`, `maxEntry a ≤ kmax`:
  `|joinC kmax a b| ≤ cbound |B| kmax (count a)`; likewise `joinKids`;
* `joinC_length_le` : for `Wf B kmax a`, `Wf B kmax b`: `|joinC kmax a b| ≤ charBound |B| kmax ≤ 2^{16 (|B|+kmax+2)^3}`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

theorem joinKids_nodup (kmax : ℕ) : ∀ (ks ks' : List CT), (∀ k ∈ ks, ∀ b, (joinC kmax k b).Nodup) →
    (joinKids kmax ks ks').Nodup
  | [], [], _ => by simp [joinKids]
  | [], _ :: _, _ => by simp [joinKids]
  | _ :: _, [], _ => by simp [joinKids]
  | k :: ks, k' :: ks', h => by
    simp only [joinKids]
    rw [List.nodup_flatMap]
    have hrest := joinKids_nodup kmax ks ks' (fun k1 hk1 => h k1 (List.mem_cons_of_mem _ hk1))
    refine ⟨fun c _ => hrest.map (fun a b hab => by simpa using hab), ?_⟩
    refine (h k (by simp) k').imp ?_
    intro c c' hne
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l', _, hl'⟩ := List.mem_map.1 hx'
    exact hne (List.cons.inj hl'.symm).1

theorem joinC_nodup (kmax : ℕ) : ∀ (a b : CT), (joinC kmax a b).Nodup := by
  intro a
  induction a using CT.ind with
  | h S y ks ih =>
    intro b
    cases b with
    | node S' y' ks' =>
      rw [joinC]
      split_ifs with hc
      · rw [List.nodup_flatMap]
        have hkk := joinKids_nodup kmax ks ks' ih
        refine ⟨fun kk _ => ?_, ?_⟩
        · exact (List.Nodup.filter _ (List.nodup_dedup _)).map (fun a b hab => by simpa using hab)
        · refine hkk.imp ?_
          intro kk kk' hne
          rw [Function.onFun, List.disjoint_left]
          intro x hx hx'
          obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
          obtain ⟨d', _, hd'⟩ := List.mem_map.1 hx'
          have := CT.node.inj hd'
          exact hne this.2.2.symm
      · exact List.nodup_nil

theorem joinKids_count (kmax : ℕ) : ∀ (ks ks' kk : List CT),
    (∀ k ∈ ks, ∀ b c, c ∈ joinC kmax k b → count c = count k) → kk ∈ joinKids kmax ks ks' →
    countL kk = countL ks
  | [], [], kk, _, h => by
    simp only [joinKids, List.mem_singleton] at h
    subst h; rfl
  | [], _ :: _, kk, _, h => by simp [joinKids] at h
  | _ :: _, [], kk, _, h => by simp [joinKids] at h
  | k :: ks, k' :: ks', kk, hk, h => by
    simp only [joinKids, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, l, hl, rfl⟩ := h
    have h1 := hk k (by simp) k' c hc
    have h2 := joinKids_count kmax ks ks' l (fun k1 hk1 => hk k1 (List.mem_cons_of_mem _ hk1)) hl
    simp only [countL, h1, h2]

theorem joinC_count (kmax : ℕ) : ∀ (a b c : CT), c ∈ joinC kmax a b → count c = count a := by
  intro a
  induction a using CT.ind with
  | h S y ks ih =>
    intro b c hc
    cases b with
    | node S' y' ks' =>
      rw [joinC] at hc
      split_ifs at hc with hcond
      · rw [List.mem_flatMap] at hc
        obtain ⟨kk, hkk, hc⟩ := hc
        obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
        have := joinKids_count kmax ks ks' kk ih hkk
        simp only [count, this]
      · simp at hc

theorem joinC_length_le_good {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Good B a) (hb : Good B b) :
    (joinC kmax a b).length ≤ cbound B.card kmax (count a) := by
  refine length_le_of_nodup (joinC_nodup kmax a b) ?_
  intro c hc
  obtain ⟨g, -, m, -⟩ := joinC_aux B kmax a b c ha hb hc
  exact ⟨g, m, (joinC_count kmax a b c hc).le⟩

/-- **`joinC` on well-formed characteristics**: at most `charBound |B| kmax` results. -/
theorem joinC_length_le_charBound {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Wf B kmax a) (hb : Wf B kmax b) :
    (joinC kmax a b).length ≤ charBound B.card kmax := by
  rw [charBound_eq_cbound]
  exact le_trans (joinC_length_le_good ha.good hb.good) (cbound_mono le_rfl le_rfl ha.count_le)

theorem charBound_le_pow (b k : ℕ) : charBound b k ≤ 2 ^ (16 * (b + k + 2) ^ 3) := by
  unfold charBound
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : (b + 1) ^ 2 ≤ (b + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : b + k + 2 ≤ b + k + 2 := le_rfl
  calc 16 * (b + 1) ^ 2 * (b + k + 2) ≤ 16 * (b + k + 2) ^ 2 * (b + k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
    _ = 16 * (b + k + 2) ^ 3 := by ring

/-- **`joinC_length_le`** (Machine.lean's statement, with the sharper constant 16). -/
theorem joinC_length_le {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Wf B kmax a) (hb : Wf B kmax b) :
    (joinC kmax a b).length ≤ 2 ^ (16 * (B.card + kmax + 2) ^ 3) :=
  le_trans (joinC_length_le_charBound ha hb) (charBound_le_pow _ _)

end CT

end Lax689794Proofs.Chars

end SourceModule53

-- Lax689794Proofs.Fun.E1
section SourceModule55

/-! ### `Lax689794Proofs.Fun.E1Wit` -/

section

/-!
# E1 (layer B): `witnesses` (the witness positions of the typical sequence)

Ids `137 …`: `allInRP`, `wpush`, `witnessesAux`, `sndF`, `witnesses`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1B

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars E1A

abbrev size : ℕ := 142

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 142 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h137 : 137 ≤ f := by omega
    simp only [h137, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extA : E1A.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1A.Δ_lt h; simp [E1A.size] at this; omega)

end E1B

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Lat` -/

section

/-!
# E1 (layer C): the lattice dynamic programme `latticeStates` / `ringTypList`

Ids `142 …`.  The functions are the Lean ones (`dedupKey`, `cellOf`, `rowCells`, `latticeRows`, `latticeStates`,
`ringTypList`); the cost is stated in terms of the bounds `4^(L₁+L₂+1)` (number of states of a cell,
`Size/Lattice.lean`) and `2(L₁+L₂)+1` (length of a state's typical sequence), `L₁, L₂` bounding the entries of `a`, `b`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1C

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B

abbrev size : ℕ := 154

theorem Δ_lt {f : ℕ} {b : Tm} (h : Δ f = some b) : f < size := by
  by_contra hf
  have hf : 154 ≤ f := by simpa [size] using hf
  have : Δ f = none := by
    unfold Δ layerΔ
    have h142 : 142 ≤ f := by omega
    simp only [h142, if_true]; unfold tbl; split <;> first | rfl | omega
  rw [this] at h; cases h

theorem extB : E1B.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1B.Δ_lt h; simp [E1B.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1B.extA extB

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

end E1C

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1Path` -/

section

/-!
# E1 (layer D): `findPath`

Ids `154 …`: `subC`, `predDom`, `findPath`, and the pair-argument form `findPathP`.
`findPath sa sb c want` = the first state of `latticeStates sa sb` (in DP order) whose `τ`-sum, minus `c`, is dominated by
`want` (`domB`), returning its lattice path.  Cost: the lattice DP plus (number of states) × (a `domB` run, exponential in
the length of the state's sequence plus `|want|`, exactly as in Lean).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace Lax689794Proofs.Fun

namespace E1D

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Chars.CT E1A E1B E1C

theorem extC : E1C.Δ ⊑ Δ := Ext.layer tbl (fun f b h => by have := E1C.Δ_lt h; simp [E1C.size] at this; omega)

theorem extA : E1A.Δ ⊑ Δ := Ext.trans E1C.extA extC

end E1D

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E1` -/

section

/-!
# E1: the table `e1Tbl` (ids `128 … 157`) and the `Embeds` statements of the sequence layer

`e1Tbl : ℕ → Option Tm` has the functions of layers A–D of `E1Seq / E1Wit / E1Lat / E1Path`;
`e1Δ = Lib.extend e1Tbl = layerΔ Lib.Δ 128 e1Tbl`.  Every `Runs`/`Embeds` theorem of E1 is stated for an arbitrary
extension `Δ'` of the layer table of the file it lives in; `E1.ext : E1D.Δ ⊑ e1Δ` (and hence, by `Ext.trans`, every
layer's table is contained in `e1Δ` and in any larger assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl …)`, see
`E1.ext_orElse_left`).

| function | id | file | `Runs` lemma (cost) | unary `Embeds` |
|---|---|---|---|---|
| `Seq.typical` | `fTypical = 134` | `E1Seq` | `typical_runs` `110 (n+1)^3` | `embeds_typical`, `embeds_typical_os` (`osCost 3`) |
| `Seq.cut`, `Seq.push` | `130`, `131` (`132`: `foldl` convention) | `E1Seq` | `cut_runs` `60 (n+1)^2`, `push_runs` `80 (n+1)^2` | — |
| `Seq.domB` | `fDomB = 135` (`fDomBP = 136`, pair) | `E1Seq` | `domB_runs` `60·3^(|a|+|b|)` (exponential, as the Lean recursion) | `embeds_domB` |
| `Chars.witnesses` (`wpush`, `witnessesAux`) | `fWitnesses = 141` (`138`, `139`) | `E1Wit` | `witnesses_runs` `150 (n+1)^3` | `embeds_witnesses`, `_os` |
| `Chars.dedupKey`, `cellOf`, `rowCells`, `latticeRows` | `144, 146, 147, 148` | `E1Lat` | `dedupKey_runs`, `cellOf_runs`, `rowCells_runs`, `latRows_runs` | — |
| `Chars.latticeStates` | `fLatticeStates = 150` | `E1Lat` | `latticeStates_runs` | — |
| `CT.ringTypList` | `fRingTypList = 152` (`fRingTypListP = 153`, pair) | `E1Lat` | `ringTypList_runs` `6000 (|a|+1)(|b|+1)(4^(L₁+L₂+1)+1)^2 (2(L₁+L₂)+3)^2`, entries `≤ L₁, L₂` | `embeds_ringTypList` (`ringCost`, `L = maxOf`) |
| `Chars.findPath` | `fFindPath = 156` (`fFindPathP = 157`, 4-tuple) | `E1Path` | `findPath_runs` (lattice DP + `4^(L+1)` many `domB`s) | `embeds_findPath` (`findPathCost`) |
-/

namespace Lax689794Proofs.Fun

namespace E1

/-- every layer table is contained in `e1Δ`. -/
theorem ext : E1D.Δ ⊑ e1Δ := by
  intro f b h
  unfold e1Δ Lib.extend layerΔ
  unfold E1D.Δ layerΔ at h
  by_cases h1 : 154 ≤ f
  · simp only [h1, if_true] at h
    have : 128 ≤ f := by omega
    simp [this, e1Tbl, h1, h]
  · simp only [h1, if_false] at h
    unfold E1C.Δ layerΔ at h
    by_cases h2 : 142 ≤ f
    · simp only [h2, if_true] at h
      have : 128 ≤ f := by omega
      simp [this, e1Tbl, h1, h2, h]
    · simp only [h2, if_false] at h
      unfold E1B.Δ layerΔ at h
      by_cases h3 : 137 ≤ f
      · simp only [h3, if_true] at h
        have : 128 ≤ f := by omega
        simp [this, e1Tbl, h1, h2, h3, h]
      · simp only [h3, if_false] at h
        unfold E1A.Δ layerΔ at h
        by_cases h4 : 128 ≤ f
        · simp only [h4, if_true] at h
          simp [h4, e1Tbl, h1, h2, h3, h]
        · simp only [h4, if_false] at h
          simp [h4, h]

theorem extA : E1A.Δ ⊑ e1Δ := Ext.trans E1D.extA ext

/-! ### the statements for the assembled table `e1Δ` (use `Embeds.ext` to pass to a larger table) -/

end E1

end Lax689794Proofs.Fun

end

end SourceModule55

-- Lax689794Proofs.Fun.ToValAlg
section SourceModule60

/-!
# `ToVal` instances for the data types of the algorithm

Types that flow through `tables`, `extract`, `realIntro`, `realJoin`, `niceOf`, `compress`, `NT.addEverywhere`,
`NT.encode`, `improveC`, `decomposeC`, `introPlans`, `joinC`, `ringTypList`, `mergeReal`, `analyze`:

| type | view |
|---|---|
| `CT` (`node S y ks`) | `cons (S) (cons (y) (ks))`, `ks` the ordinary list view |
| `RT` (`node X ks`) | `cons (X) (ks)` |
| `NT` | `leaf = 0`, `intro v c = (1, (v, c))`, `forget v c = (2, (v, c))`, `join a b = (3, (a, b))` (right-nested `cons`) |
| `CNode` | `cons bag junk` |
| `AR` (`run S chain ks`) | `cons S (cons chain ks)` |
| `Cut` | `t1 f = (1, f)`, `t2 f = (2, f)` |
| `WPlan` | `endAt c = (1, c)`, `whole ps = (2, ps)` |
| `Plan` | `att c chain M = (1, (c, (chain, M)))`, `top pre w = (2, (pre, w))` |
| `WithTop ℕ` (`CT.key`) | as `Option ℕ` (`⊤ = 0`, `↑n = (1, n)`) |

Everything else is already an instance of `Prod/List/Option/ℕ/Bool/Finset ℕ`: `LState = List ℕ × List (ℕ × ℕ)`,
`List (List ℕ × Plan × CT)` (`introPlans`), `Option RT`, `Option (List AR)`, lattice paths `List (ℕ × ℕ)`, …
`Adj` (a function) is *not* a value: the machine receives the graph word `x` and reads adjacency off it (`adjOfWord`).

Injectivity of the nested ones is proved by mutual structural recursion.  After each instance a `toVal_*` simp lemma
gives the view in terms of the *ordinary* list/option views (`encCTL ks = toVal ks` etc.).
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## `CT` -/

theorem encCTL_eq : ∀ ks : List CT, encCTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encCTL, toVal_cons]; rw [encCTL_eq ks]; rfl

@[simp] theorem toVal_ct (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    toVal (CT.node S y ks) = Val.cons (toVal S) (Val.cons (toVal y) (toVal ks)) := by
  show encCT _ = _
  simp only [encCT, encCTL_eq]

/-! ## `RT` -/

theorem encRTL_eq : ∀ ks : List RT, encRTL ks = toVal ks
  | [] => rfl
  | k :: ks => by simp only [encRTL, toVal_cons]; rw [encRTL_eq ks]; rfl

@[simp] theorem toVal_rt (X : Finset ℕ) (ks : List RT) :
    toVal (RT.node X ks) = Val.cons (toVal X) (toVal ks) := by
  show encRT _ = _
  simp only [encRT, encRTL_eq]

/-! ## `NT` -/

@[simp] theorem toVal_nt_leaf : toVal NT.leaf = Val.nat 0 := by rfl

@[simp] theorem toVal_nt_intro (v : ℕ) (c : NT) :
    toVal (NT.intro v c) = Val.cons (.nat 1) (.cons (.nat v) (toVal c)) := by rfl

@[simp] theorem toVal_nt_forget (v : ℕ) (c : NT) :
    toVal (NT.forget v c) = Val.cons (.nat 2) (.cons (.nat v) (toVal c)) := by rfl

@[simp] theorem toVal_nt_join (a b : NT) :
    toVal (NT.join a b) = Val.cons (.nat 3) (.cons (toVal a) (toVal b)) := by rfl

/-! ## `CNode`, `AR` -/

/-! ## `CT.Cut`, `CT.WPlan`, `CT.Plan` -/

/-! ## `WithTop ℕ` (the key of `CT.key`) -/

end Lax689794Proofs.Fun

end SourceModule60

-- Lax689794Proofs.Size.Plans
section SourceModule61

/-!
# Size bounds (P1), part 3: the number of introduce plans

For a run tree `t` with `Good B t` and `maxEntry t ≤ kmax` (so every run sequence has length `≤ Y := 2 kmax + 1`),
with `K := 4 kmax + 4 = 2Y + 2`:

* `winPlans v lo t` has at most `K^(2·count t − 1)` elements (`kidChoices v ks`: at most `K^(2·countL ks)`);
* `wtopPlans v t` has at most `(2Y+1)·K^(2·count t − 1)`;
* `allChains S N` has at most `(2^|S| + 1)^(|S|+2)`; `attachPlans v N t` at most `(2Y+1)` times that;
* `introPlans v N t` has at most `count t · A` elements, `A = (2Y+1)(K^(2M) + (2^b+1)^(b+2))` when `count t ≤ M`,
  `|S| ≤ b` for all labels.

With `M = runBound b`, this is `≤ 2^(64 (b+kmax+2)^3)` (`introPlans_length_le`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

theorem count_pos (t : CT) : 1 ≤ count t := by
  cases t with
  | node S y ks => simp [count]

theorem count_le_countL_of_mem : ∀ {ks : List CT} {k : CT}, k ∈ ks → count k ≤ countL ks
  | [], k, h => by simp at h
  | k' :: ks, k, h => by
    simp only [countL]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := count_le_countL_of_mem h
      omega

/-- The run sequences of a `Good`, `≤ kmax`-bounded run have length `≤ 2 kmax + 1`. -/
theorem y_length_le {B S : Finset ℕ} {y : List ℕ} {ks : List CT} {kmax : ℕ} (hg : Good B (node S y ks))
    (hm : maxEntry (node S y ks) ≤ kmax) : y.length ≤ 2 * kmax + 1 := by
  have h1 : ∀ x ∈ y, x ≤ kmax := ((maxEntry_le_iff).1 hm).1
  have := typical_length_le' h1
  rwa [hg.typical_eq] at this

theorem kids_good {B S : Finset ℕ} {y : List ℕ} {ks : List CT} {kmax : ℕ} (hg : Good B (node S y ks))
    (hm : maxEntry (node S y ks) ≤ kmax) :
    (∀ k ∈ ks, Good B k) ∧ (∀ k ∈ ks, maxEntry k ≤ kmax) :=
  ⟨hg.kids, ((maxEntry_le_iff).1 hm).2⟩

theorem pow_step {K c : ℕ} (hK : 2 ≤ K) (hc : 1 ≤ c) : 1 + K ^ (2 * c - 1) ≤ K ^ (2 * c) := by
  have h1 : 1 ≤ K ^ (2 * c - 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : K ^ (2 * c) = K * K ^ (2 * c - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2]
  nlinarith

theorem pow_step2 {K n Y : ℕ} (hK : K = 2 * Y + 2) : 2 * Y + K ^ (2 * n) ≤ K ^ (2 * n + 1) := by
  have h1 : 1 ≤ K ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  generalize K ^ (2 * n) = P at h1 ⊢
  rw [hK]
  nlinarith

mutual
theorem winPlans_length_le_rec (v kmax : ℕ) (B : Finset ℕ) : ∀ (lo : ℕ) (t : CT), Good B t → maxEntry t ≤ kmax →
    (winPlans v lo t).length ≤ (4 * kmax + 4) ^ (2 * count t - 1)
  | lo, node S y ks, hg, hm => by
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    have hy := y_length_le hg hm
    have hkc := kidChoices_length_le_rec v kmax B ks hgk hmk
    have hcount : 2 * count (node S y ks) - 1 = 2 * countL ks + 1 := by simp only [count]; omega
    rw [hcount]
    have h := pow_step2 (K := 4 * kmax + 4) (n := countL ks) (Y := 2 * kmax + 1) (by ring)
    simp only [winPlans, List.length_append, List.length_map, List.length_range']
    omega
theorem kidChoices_length_le_rec (v kmax : ℕ) (B : Finset ℕ) : ∀ (ks : List CT), (∀ k ∈ ks, Good B k) →
    (∀ k ∈ ks, maxEntry k ≤ kmax) → (kidChoices v ks).length ≤ (4 * kmax + 4) ^ (2 * countL ks)
  | [], _, _ => by simp [kidChoices, countL]
  | k :: ks, hg, hm => by
    have h1 := winPlans_length_le_rec v kmax B 0 k (hg k (by simp)) (hm k (by simp))
    have h2 := kidChoices_length_le_rec v kmax B ks (fun k' hk' => hg k' (List.mem_cons_of_mem _ hk'))
      (fun k' hk' => hm k' (List.mem_cons_of_mem _ hk'))
    have h3 : 1 + (4 * kmax + 4) ^ (2 * count k - 1) ≤ (4 * kmax + 4) ^ (2 * count k) :=
      pow_step (by omega) (count_pos k)
    have h4 : (kidChoices v (k :: ks)).length =
        (1 + (winPlans v 0 k).length) * (kidChoices v ks).length := by
      simp only [kidChoices]
      rw [length_flatMap_eq (n := (kidChoices v ks).length)]
      · simp only [List.length_cons, List.length_map]; rw [Nat.add_comm]
      · intro o _; simp
    rw [h4, countL, mul_add, pow_add]
    exact Nat.mul_le_mul (le_trans (by omega) h3) h2
end

theorem winPlans_length_le_pair : (type_of% @winPlans_length_le_rec) ∧ (type_of% @kidChoices_length_le_rec) :=
  ⟨@winPlans_length_le_rec, @kidChoices_length_le_rec⟩

theorem winPlans_length_le : type_of% @winPlans_length_le_rec := winPlans_length_le_pair.1

theorem wtopPlans_length_le (v kmax : ℕ) (B : Finset ℕ) {t : CT} (hg : Good B t) (hm : maxEntry t ≤ kmax) :
    (wtopPlans v t).length ≤ (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * count t - 1) := by
  cases t with
  | node S y ks =>
    have hy := y_length_le hg hm
    have hW : ∀ lo, (winPlans v lo (node S y ks)).length ≤ (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) :=
      fun lo => winPlans_length_le v kmax B lo _ hg hm
    set W := (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) with hWdef
    have h1 : ((List.range y.length).flatMap fun f =>
        (winPlans v f (node S y ks)).map fun p =>
          (Plan.top (some (Cut.t1 f)) p.1, node S (y.take (f + 1)) [p.2.1], p.2.2)).length ≤ y.length * W := by
      refine le_trans (length_flatMap_le (n := W) ?_) (by simp)
      intro f _
      simpa using hW f
    have h2 : ((List.range (y.length - 1)).flatMap fun f =>
        (winPlans v (f + 1) (node S y ks)).map fun p =>
          (Plan.top (some (Cut.t2 f)) p.1, node S (y.take (f + 1)) [p.2.1], p.2.2)).length ≤ (y.length - 1) * W := by
      refine le_trans (length_flatMap_le (n := W) ?_) (by simp)
      intro f _
      simpa using hW (f + 1)
    have h0 := hW 0
    simp only [wtopPlans, List.length_append, List.length_map]
    have h3 : y.length * W ≤ (2 * kmax + 1) * W := Nat.mul_le_mul_right _ hy
    have h4 : (y.length - 1) * W ≤ (2 * kmax + 1) * W := Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-! ## `allChains` -/

theorem chainsGo_length_le (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ) (chain : List (Finset ℕ)),
    (chainsGo cands fuel bound chain).length ≤ (cands.length + 1) ^ (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain
    simp only [chainsGo, List.length_map]
    have := List.length_filter_le (fun x => decide (x ⊆ bound)) cands
    simpa using le_trans this (by omega)
  | succ f ih =>
    intro bound chain
    simp only [chainsGo, List.length_append, List.length_map]
    have h1 := List.length_filter_le (fun x => decide (x ⊆ bound)) cands
    have h2 : ((cands.filter (fun X => decide (X ⊆ bound) && (chain.isEmpty || decide (X ⊂ bound)))).flatMap
        (fun X => chainsGo cands f X (chain ++ [X]))).length ≤ cands.length * (cands.length + 1) ^ (f + 1) := by
      refine le_trans (length_flatMap_le (n := (cands.length + 1) ^ (f + 1)) (fun X _ => ih X _)) ?_
      exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
    have h3 : cands.length ≤ (cands.length + 1) ^ (f + 1) :=
      le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) _)
    have h4 : (cands.length + 1) ^ (f + 1 + 1) = cands.length * (cands.length + 1) ^ (f + 1) +
        (cands.length + 1) ^ (f + 1) := by ring
    omega

theorem chainCands_length (S N : Finset ℕ) : (chainCands S N).length = 2 ^ (S \ N).card := by
  simp [chainCands, List.length_sublists]

theorem allChains_length_le {S : Finset ℕ} (N : Finset ℕ) {b : ℕ} (hS : S.card ≤ b) :
    (allChains S N).length ≤ (2 ^ b + 1) ^ (b + 2) := by
  unfold allChains
  refine le_trans (chainsGo_length_le _ _ _ _) ?_
  rw [chainCands_length]
  have h1 : 2 ^ (S \ N).card ≤ 2 ^ b :=
    Nat.pow_le_pow_right (by norm_num) (le_trans (Finset.card_le_card Finset.sdiff_subset) hS)
  calc (2 ^ (S \ N).card + 1) ^ (S.card + 1 + 1) ≤ (2 ^ b + 1) ^ (S.card + 1 + 1) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 ^ b + 1) ^ (b + 2) := Nat.pow_le_pow_right (by positivity) (by omega)

theorem attachPlans_length_le (v kmax : ℕ) (B : Finset ℕ) (N : Finset ℕ) {b : ℕ} {t : CT} (hg : Good B t)
    (hm : maxEntry t ≤ kmax) (hb : t.S.card ≤ b) :
    (attachPlans v N t).length ≤ (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) := by
  cases t with
  | node S y ks =>
    have hy := y_length_le hg hm
    have hc := allChains_length_le (S := S) N (b := b) hb
    simp only [attachPlans]
    refine le_trans (length_flatMap_le (n := 4 * kmax + 3) ?_) (Nat.mul_le_mul_right _ hc)
    intro cm _
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range]
    omega

/-! ## `introPlans` -/

theorem introKids_length_le (v : ℕ) (N S : Finset ℕ) (y : List ℕ) (f : CT → ℕ) :
    ∀ (ks pre : List CT), (∀ k ∈ ks, (introPlans v N k).length ≤ f k) →
      (introKids v N S y pre ks).length ≤ (ks.map f).sum
  | [], _, _ => by simp [introKids]
  | k :: post, pre, h => by
    simp only [introKids, List.length_append, List.length_map, List.map_cons, List.sum_cons]
    have h1 := h k (by simp)
    have h2 := introKids_length_le v N S y f post (pre ++ [k]) (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    omega

theorem sum_map_count_le (A : ℕ) : ∀ (ks : List CT), (ks.map (fun k => count k * A)).sum = countL ks * A
  | [] => by simp [countL]
  | k :: ks => by
    simp only [List.map_cons, List.sum_cons, countL, sum_map_count_le A ks]
    ring

/-- **The number of introduce plans**, with the run bound `M` and the label bound `b` as parameters. -/
theorem introPlans_length_le_aux (v kmax : ℕ) (B : Finset ℕ) (N : Finset ℕ) (M b : ℕ)
    (hb : ∀ S : Finset ℕ, S ⊆ B → S.card ≤ b) :
    ∀ (t : CT), Good B t → maxEntry t ≤ kmax → count t ≤ M →
      (introPlans v N t).length ≤ count t * ((4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) +
        (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3)) := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro hg hm hc
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    set A := (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) with hA
    have hw := wtopPlans_length_le v kmax B hg hm
    have ha := attachPlans_length_le v kmax B N (b := b) hg hm (hb S hg.label_sub)
    have hpow : (4 * kmax + 4) ^ (2 * count (node S y ks) - 1) ≤ (4 * kmax + 4) ^ (2 * M) :=
      Nat.pow_le_pow_right (by omega) (by have := count_pos (node S y ks); omega)
    have hw' : (wtopPlans v (node S y ks)).length ≤ (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) :=
      le_trans hw (Nat.mul_le_mul_left _ hpow)
    have hkids : (introKids v N S y [] ks).length ≤ countL ks * A := by
      have := introKids_length_le v N S y (fun k => count k * A) ks [] (by
        intro k hk
        exact ih k hk (hgk k hk) (hmk k hk)
          (le_trans (count_le_countL_of_mem hk) (by simp only [count] at hc; omega)))
      rwa [sum_map_count_le] at this
    have hcount : count (node S y ks) * A = A + countL ks * A := by
      simp only [count]; ring
    rw [hcount]
    have h1 := List.length_filter_le (fun p : Plan × CT × Finset ℕ => decide (N ⊆ p.2.2))
      (wtopPlans v (node S y ks))
    simp only [introPlans, List.length_append, List.length_map]
    by_cases hNS : N ⊆ S
    · simp only [hNS, if_true, List.length_map]
      omega
    · simp only [hNS, if_false, List.length_nil]
      omega

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem four_mul_le (kmax : ℕ) : 4 * kmax + 4 ≤ 2 ^ (kmax + 2) := by
  have := succ_le_two_pow kmax
  rw [pow_add]; omega

theorem intro_exponent_le (b kmax : ℕ) :
    (2 * b + 2) + (kmax + 2) + ((kmax + 2) * (2 * runBound b) + (b + 1) * (b + 2)) + 1 ≤
      64 * (b + kmax + 2) ^ 3 := by
  unfold runBound
  set s := b + kmax + 2 with hs
  have h2 : 2 ≤ s := by omega
  have hb1 : b + 1 ≤ s := by omega
  have hk2 : kmax + 2 ≤ s := by omega
  have hb2 : b + 2 ≤ s := by omega
  have e1 : (kmax + 2) * (2 * ((2 * b + 2) * (2 * b + 2))) ≤ 8 * s ^ 3 := by
    have : (kmax + 2) * (2 * ((2 * b + 2) * (2 * b + 2))) = 8 * ((kmax + 2) * ((b + 1) * (b + 1))) := by ring
    rw [this]
    have h := Nat.mul_le_mul hk2 (Nat.mul_le_mul hb1 hb1)
    have h' : s * (s * s) = s ^ 3 := by ring
    omega
  have e2 : (b + 1) * (b + 2) ≤ s ^ 3 := by
    have := Nat.mul_le_mul hb1 hb2
    have h3 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have e3 : 2 * b + 2 + (kmax + 2) + 1 ≤ 3 * s := by omega
  have e4 : 3 * s ≤ s ^ 3 := by
    have h5 : s * 3 ≤ s * (s * s) := Nat.mul_le_mul_left s (by nlinarith)
    have h' : s * (s * s) = s ^ 3 := by ring
    omega
  omega

/-- **`introPlans_length_le`** (P1 (a)): the number of introduce plans of a well-formed characteristic. -/
theorem introPlans_length_le {v : ℕ} {N B : Finset ℕ} {kmax : ℕ} {t : CT} (hw : t.Wf B kmax) :
    (introPlans v N t).length ≤ 2 ^ (64 * (B.card + kmax + 2) ^ 3) := by
  have hb : ∀ S : Finset ℕ, S ⊆ B → S.card ≤ B.card := fun S h => Finset.card_le_card h
  have h := introPlans_length_le_aux v kmax B N (runBound B.card) B.card hb t hw.good hw.bounded hw.count_le
  refine le_trans h ?_
  set b := B.card
  set M := runBound b with hM
  have hM1 : M ≤ 2 ^ (2 * b + 2) := by
    rw [hM]; unfold runBound
    have h1 : (b + 1) ≤ 2 ^ b := succ_le_two_pow b
    have h2 : (2 * b + 2) * (2 * b + 2) = 4 * ((b + 1) * (b + 1)) := by ring
    have h3 : (b + 1) * (b + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul h1 h1
    have h4 : 2 ^ (2 * b + 2) = 4 * (2 ^ b * 2 ^ b) := by
      rw [show 2 * b + 2 = b + b + 2 by ring, pow_add, pow_add]; ring
    rw [h2, h4]
    omega
  have hK : (4 * kmax + 4) ^ (2 * M) ≤ 2 ^ ((kmax + 2) * (2 * M)) := by
    rw [pow_mul 2 (kmax + 2) (2 * M)]
    exact Nat.pow_le_pow_left (four_mul_le kmax) _
  have hC : (2 ^ b + 1) ^ (b + 2) ≤ 2 ^ ((b + 1) * (b + 2)) := by
    have : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := b); omega
    calc (2 ^ b + 1) ^ (b + 2) ≤ (2 ^ (b + 1)) ^ (b + 2) := Nat.pow_le_pow_left this _
      _ = _ := by rw [← pow_mul]
  have h34 : 4 * kmax + 3 ≤ 2 ^ (kmax + 2) := le_trans (by omega) (four_mul_le kmax)
  set E1 := (kmax + 2) * (2 * M)
  set E2 := (b + 1) * (b + 2)
  have hA : (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) ≤
      2 ^ (kmax + 2) * 2 ^ (E1 + E2 + 1) := by
    have a1 : (4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) ≤ 2 ^ (kmax + 2) * 2 ^ E1 := Nat.mul_le_mul h34 hK
    have a2 : (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3) ≤ 2 ^ E2 * 2 ^ (kmax + 2) := Nat.mul_le_mul hC h34
    have b1 : 2 ^ E1 ≤ 2 ^ (E1 + E2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b2 : 2 ^ E2 ≤ 2 ^ (E1 + E2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (E1 + E2 + 1) = 2 * 2 ^ (E1 + E2) := by rw [pow_succ]; ring
    rw [this]
    nlinarith [Nat.mul_le_mul_left (2 ^ (kmax + 2)) b1, Nat.mul_le_mul_left (2 ^ (kmax + 2)) b2]
  calc t.count * ((4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3))
      ≤ M * ((4 * kmax + 3) * (4 * kmax + 4) ^ (2 * M) + (2 ^ b + 1) ^ (b + 2) * (4 * kmax + 3)) :=
        Nat.mul_le_mul_right _ hw.count_le
    _ ≤ 2 ^ (2 * b + 2) * (2 ^ (kmax + 2) * 2 ^ (E1 + E2 + 1)) := Nat.mul_le_mul hM1 hA
    _ = 2 ^ ((2 * b + 2) + (kmax + 2) + (E1 + E2 + 1)) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (64 * (b + kmax + 2) ^ 3) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have := intro_exponent_le b kmax
      omega

end CT

end Lax689794Proofs.Chars

end SourceModule61

-- Lax689794Proofs.Size.RealC
section SourceModule62

/-! ### `Lax689794Proofs.Size.RealA` -/

section

/-!
# Size bounds (P1), part 7: sizes of real trees (1): the measure `AR.nsz`

`AR.nsz` counts the nodes of `AR.toRT`: `chsz` of the chains (a chain node plus the size of its junk subtrees; an empty chain
still yields one node) plus the `w` of the kids.

* `toRT_size`      : `(AR.toRT r).size = r.nsz`;
* `analyze_w_le`   : `(analyze B t).w ≤ t.size` (so `(analyze B t).toRT.size ≤ t.size`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem sizeL_eq' : ∀ ks : List RT, RT.sizeL ks = (ks.map RT.size).sum
  | [] => rfl
  | k :: ks => by simp [RT.sizeL, sizeL_eq' ks]

theorem size_node' (X : Finset ℕ) (ks : List RT) : (RT.node X ks).size = 1 + (ks.map RT.size).sum := by
  simp [RT.size, sizeL_eq']

/-- Size of the junk of a chain node. -/
def CNode.jsz (n : CNode) : ℕ := (n.junk.map RT.size).sum

/-- Nodes contributed by a chain: one per chain node (at least one), plus the junk. -/
def chsz (ns : List CNode) : ℕ := max 1 ns.length + (ns.map CNode.jsz).sum

mutual
/-- The number of nodes of `toRT`. -/
def AR.nsz : AR → ℕ
  | .run _ c ks => chsz c + AR.nszL ks
def AR.nszL : List AR → ℕ
  | [] => 0
  | k :: ks => AR.nsz k + AR.nszL ks
end

theorem AR.nszL_eq : ∀ ks : List AR, AR.nszL ks = (ks.map AR.nsz).sum
  | [] => rfl
  | k :: ks => by simp [AR.nszL, AR.nszL_eq ks]

theorem chainToRT_size : ∀ (c : List CNode) (ks : List RT),
    (AR.chainToRT c ks).size = chsz c + (ks.map RT.size).sum
  | [], ks => by simp [AR.chainToRT, size_node', chsz]
  | [n], ks => by
    simp [AR.chainToRT, size_node', chsz, CNode.jsz, List.sum_append]
    omega
  | n :: m :: r, ks => by
    have ih := chainToRT_size (m :: r) ks
    simp only [AR.chainToRT, size_node', List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ih] 
    simp only [chsz, List.length_cons, List.map_cons, List.sum_cons, CNode.jsz]
    omega

mutual
theorem toRT_size_rec : ∀ r : AR, r.toRT.size = r.nsz
  | .run S c ks => by
    rw [AR.toRT_run, chainToRT_size, AR.nsz, ← AR.toRTL_eq, toRTL_size_rec ks]
theorem toRTL_size_rec : ∀ ks : List AR, ((AR.toRTL ks).map RT.size).sum = AR.nszL ks
  | [] => rfl
  | k :: ks => by
    simp only [AR.toRTL, List.map_cons, List.sum_cons, AR.nszL, toRT_size_rec k, toRTL_size_rec ks]
end

theorem toRT_size_pair : (type_of% @toRT_size_rec) ∧ (type_of% @toRTL_size_rec) :=
  ⟨@toRT_size_rec, @toRTL_size_rec⟩

theorem toRT_size : type_of% @toRT_size_rec := toRT_size_pair.1

theorem sum_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [List.filter_cons, h, ih.symm]; omega
    · simp only [Bool.not_eq_true] at h
      simp [List.filter_cons, h, ih.symm]; omega

theorem sortAR_nsz (S : Finset ℕ) (l : List AR) : ((sortAR S l).map AR.nsz).sum = (l.map AR.nsz).sum := by
  unfold sortAR
  exact ((List.mergeSort_perm _ _).map _).sum_eq

theorem analyzeNode_gen (S : Finset ℕ) (X : Finset ℕ) (kids : List (RT × AR)) (pr : RT × AR → Bool)
    (hk : ∀ p ∈ kids, p.2.nsz ≤ p.1.size) :
    (match (kids.filter (fun p => !pr p)).map Prod.snd with
      | [] => AR.run S [⟨X, (kids.filter pr).map Prod.fst⟩] []
      | [k] => if k.S = S then AR.run S (⟨X, (kids.filter pr).map Prod.fst⟩ :: k.chain) k.kids
               else AR.run S [⟨X, (kids.filter pr).map Prod.fst⟩] [k]
      | ks => AR.run S [⟨X, (kids.filter pr).map Prod.fst⟩] (sortAR S ks)).nsz ≤
      1 + (kids.map (fun p => p.1.size)).sum := by
  have hsplit := sum_filter_split kids pr (fun p => p.1.size)
  have hQ : (((kids.filter (fun p => !pr p)).map Prod.snd).map AR.nsz).sum ≤
      ((kids.filter (fun p => !pr p)).map (fun p => p.1.size)).sum := by
    rw [List.map_map]
    apply List.sum_le_sum
    intro p hp
    exact hk p (List.mem_of_mem_filter hp)
  have hJ : ((((kids.filter pr).map Prod.fst).map RT.size).sum) =
      ((kids.filter pr).map (fun p => p.1.size)).sum := by
    rw [List.map_map]; rfl
  split
  · rename_i hc
    rw [hc] at hQ
    simp only [AR.nsz, chsz, CNode.jsz, AR.nszL, List.length_singleton, List.map_singleton, List.sum_singleton,
      List.sum_nil, List.map_nil] at *
    omega
  · rename_i k hc
    rw [hc] at hQ
    simp only [List.map_singleton, List.sum_singleton] at hQ
    rcases k with ⟨S', c, ks'⟩
    simp only [AR.S, AR.chain, AR.kids]
    by_cases hS : S' = S
    · simp only [hS, ↓reduceIte]
      simp only [AR.nsz, chsz, CNode.jsz, List.length_cons, List.map_cons, List.sum_cons] at *
      omega
    · simp only [hS, ↓reduceIte]
      simp only [AR.nsz, chsz, CNode.jsz, AR.nszL, List.length_singleton, List.map_singleton,
        List.sum_singleton, add_zero] at *
      omega
  · rename_i hne hne1
    simp only [AR.nsz, chsz, CNode.jsz, List.length_singleton, List.map_singleton, List.sum_singleton,
      AR.nszL_eq, sortAR_nsz] at *
    omega

theorem analyze_nsz_le (B : Finset ℕ) : ∀ t : RT, (analyze B t).nsz ≤ t.size := by
  intro t
  induction t using RT.ind with
  | h X ks ih =>
    rw [analyze_node, size_node']
    have hk : ∀ p ∈ ks.map (fun k => (k, analyze B k)), p.2.nsz ≤ p.1.size := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact ih k hk
    have hks : (ks.map RT.size).sum = ((ks.map (fun k => (k, analyze B k))).map (fun p => p.1.size)).sum := by
      rw [List.map_map]; rfl
    rw [hks]
    exact analyzeNode_gen (X ∩ B) X _ (fun p => p.2.isLeaf && decide (p.2.S ⊆ X ∩ B)) hk

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealB` -/

section

/-!
# Size bounds (P1), part 8: sizes of real trees (2): `applyPlan`

`planCost` bounds the growth of `AR.nsz` (= size of the reassembled tree) under `applyRun`:
a first-type cut duplicates one chain node (`dupAfter`), a region plan adds one node per `endAt`, a new branch adds its
`branchRT` (`chain.length + 1` nodes).  For a plan of `introPlans v N T` the number of `endAt`'s is at most the number of
leaf runs of `T` (`wcost_le_leaves`: the `endAt`'s of a plan form an antichain of runs).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## chains -/

theorem chsz_dupAfter_le (i : ℕ) (ns : List CNode) : chsz (dupAfter i ns) ≤ chsz ns + 1 := by
  unfold dupAfter
  split
  · omega
  · rename_i n hn
    have h1 : (ns.take (i + 1) ++ [(⟨n.bag, []⟩ : CNode)] ++ ns.drop (i + 1)).length = ns.length + 1 := by
      simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
      have : i + 1 ≤ ns.length := by
        have := (List.getElem?_eq_some_iff.1 hn).1; omega
      omega
    have h2 : ((ns.take (i + 1) ++ [(⟨n.bag, []⟩ : CNode)] ++ ns.drop (i + 1)).map CNode.jsz).sum =
        (ns.map CNode.jsz).sum := by
      have := congrArg (fun l => (l.map CNode.jsz).sum) (List.take_append_drop (i + 1) ns)
      simp only [List.map_append, List.sum_append] at this ⊢
      simp [CNode.jsz]
    unfold chsz
    rw [h1, h2]
    omega

theorem sum_jsz_mapIdx_le (g : ℕ → ℕ) : ∀ (ns : List CNode) (f : ℕ → CNode → CNode),
    (∀ i n, (f i n).jsz ≤ n.jsz + g i) →
    ((ns.mapIdx f).map CNode.jsz).sum ≤ (ns.map CNode.jsz).sum + ∑ i ∈ Finset.range ns.length, g i
  | [], f, _ => by simp
  | n :: r, f, h => by
    have ih := sum_jsz_mapIdx_le (fun i => g (i + 1)) r (fun i => f (i + 1)) (fun i m => h (i + 1) m)
    have h0 := h 0 n
    simp only [List.mapIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    omega

theorem chsz_addV_le (v s : ℕ) (e : Option ℕ) (ns : List CNode) : chsz (addV v s e ns) ≤ chsz ns := by
  unfold addV chsz
  rw [List.length_mapIdx]
  refine Nat.add_le_add_left ((sum_jsz_mapIdx_le (fun _ => 0) ns _ ?_).trans (by simp)) _
  intro i n
  split_ifs <;> simp [CNode.jsz]

theorem chsz_addJunk_le (x : ℕ) (br : RT) (ns : List CNode) : chsz (addJunk x br ns) ≤ chsz ns + br.size := by
  unfold addJunk chsz
  rw [List.length_mapIdx]
  have := sum_jsz_mapIdx_le (fun i => if i = x then br.size else 0) ns
    (fun i n => if i = x then ⟨n.bag, n.junk ++ [br]⟩ else n)
    (by
      intro i n
      split_ifs <;> simp [CNode.jsz, List.sum_append])
  have h2 : ∑ i ∈ Finset.range ns.length, (if i = x then br.size else 0) ≤ br.size := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  omega

theorem chsz_cutAt_le (y w : List ℕ) (c : Cut) (ns : List CNode) : chsz (cutAt y w c ns).1 ≤ chsz ns + 1 := by
  cases c with
  | t1 f => exact chsz_dupAfter_le _ _
  | t2 f => simp [cutAt]

/-! ## region plans -/

mutual
/-- The number of `endAt`'s of a region plan. -/
def wcost : WPlan → ℕ
  | .endAt _ => 1
  | .whole ps => wcostL ps
def wcostL : List (Option WPlan) → ℕ
  | [] => 0
  | p :: ps => wcostO p + wcostL ps
def wcostO : Option WPlan → ℕ
  | none => 0
  | some p => wcost p
end

mutual
theorem processRun_nsz_le_rec (v : ℕ) (pre : Option Cut) : ∀ (wp : WPlan) (r : AR),
    (processRun v pre wp r).nsz ≤ r.nsz + (if pre.isSome then 1 else 0) + wcost wp
  | wp, .run S ns ks => by
    cases wp with
    | endAt c =>
      simp only [processRun, AR.nsz, wcost]
      rcases pre with _ | c'
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        have h1 := chsz_addV_le v 0 (some (cutAt (typical (ns.map fun n : CNode => n.bag.card))
          (witnesses (ns.map fun n : CNode => n.bag.card)) c ns).2) (cutAt (typical (ns.map fun n : CNode => n.bag.card))
          (witnesses (ns.map fun n : CNode => n.bag.card)) c ns).1
        have h2 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c ns
        omega
      · simp only [Option.isSome_some, if_true]
        refine le_trans (Nat.add_le_add_right (chsz_addV_le _ _ _ _) _) ?_
        have h1 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c' 
          (cutAt (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c ns).1
        have h2 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c ns
        omega
    | whole ps =>
      simp only [processRun, AR.nsz, wcost]
      have h3 := applyKids_nszL_le_rec v ps ks
      rcases pre with _ | c'
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        have h1 := chsz_addV_le v 0 none ns
        omega
      · simp only [Option.isSome_some, if_true]
        refine le_trans (Nat.add_le_add_right (chsz_addV_le _ _ _ _) _) ?_
        have h1 := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card)) (witnesses (ns.map fun n : CNode => n.bag.card)) c' ns
        omega
theorem applyKids_nszL_le_rec (v : ℕ) : ∀ (ps : List (Option WPlan)) (ks : List AR),
    AR.nszL (applyKids v ps ks) ≤ AR.nszL ks + wcostL ps
  | [], ks => by simp [applyKids, wcostL]
  | _ :: _, [] => by simp [applyKids, AR.nszL]
  | p :: ps, k :: ks => by
    have h1 := applyOpt_nsz_le_rec v p k
    have h2 := applyKids_nszL_le_rec v ps ks
    simp only [applyKids, AR.nszL, wcostL]
    omega
theorem applyOpt_nsz_le_rec (v : ℕ) : ∀ (p : Option WPlan) (k : AR), (applyOpt v p k).nsz ≤ k.nsz + wcostO p
  | none, k => by simp [applyOpt, wcostO]
  | some p, k => by
    have := processRun_nsz_le_rec v none p k
    simpa [applyOpt, wcostO] using this
end

theorem processRun_nsz_le_pair : (type_of% @processRun_nsz_le_rec) ∧ (type_of% @applyKids_nszL_le_rec) ∧ (type_of% @applyOpt_nsz_le_rec) :=
  ⟨@processRun_nsz_le_rec, @applyKids_nszL_le_rec, @applyOpt_nsz_le_rec⟩

theorem processRun_nsz_le : type_of% @processRun_nsz_le_rec := processRun_nsz_le_pair.1

/-! ## plans -/

/-- The growth of the reassembled tree under a plan. -/
def planCost : Plan → ℕ
  | .att c chain _ => (if c.isSome then 1 else 0) + chain.length + 1
  | .top pre w => (if pre.isSome then 1 else 0) + wcost w

theorem branchRT_size (v : ℕ) (chain : List (Finset ℕ)) (M : Finset ℕ) :
    (branchRT v chain M).size = chain.length + 1 := by
  induction chain with
  | nil => simp [branchRT, size_node']
  | cons X chain ih =>
    have : branchRT v (X :: chain) M = RT.node X [branchRT v chain M] := by simp [branchRT]
    rw [this, size_node']
    simp [ih]
    omega

theorem applyAt_nsz_le (v : ℕ) : ∀ (p : Plan) (r : AR), (applyAt v p r).nsz ≤ r.nsz + planCost p
  | .att c chain M, .run S ns ks => by
    simp only [applyAt, AR.nsz, planCost]
    refine le_trans (Nat.add_le_add_right (chsz_addJunk_le _ _ _) _) ?_
    rw [branchRT_size]
    rcases c with _ | ct
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      omega
    · simp only [Option.isSome_some, if_true]
      have := chsz_cutAt_le (typical (ns.map fun n : CNode => n.bag.card))
        (witnesses (ns.map fun n : CNode => n.bag.card)) ct ns
      omega
  | .top pre w, r => by
    simpa [applyAt, planCost, add_assoc] using processRun_nsz_le v pre w r

theorem modifyNth_nszL_le {f : AR → AR} {d : ℕ} (hf : ∀ r, (f r).nsz ≤ r.nsz + d) :
    ∀ (i : ℕ) (ks : List AR), AR.nszL (modifyNth f i ks) ≤ AR.nszL ks + d
  | _, [] => by simp [modifyNth, AR.nszL]
  | 0, k :: ks => by
    have := hf k
    simp only [modifyNth, AR.nszL]; omega
  | i + 1, k :: ks => by
    have := modifyNth_nszL_le hf i ks
    simp only [modifyNth, AR.nszL]; omega

theorem applyRun_nsz_le (v : ℕ) (p : Plan) : ∀ (path : List ℕ) (r : AR),
    (applyRun v p path r).nsz ≤ r.nsz + planCost p
  | [], r => by simpa [applyRun] using applyAt_nsz_le v p r
  | i :: rest, .run S ns ks => by
    have := modifyNth_nszL_le (f := applyRun v p rest) (d := planCost p)
      (fun r => applyRun_nsz_le v p rest r) i ks
    simp only [applyRun, AR.nsz]
    omega

/-- **`applyPlan` grows the tree by at most `planCost`.** -/
theorem applyPlan_size_le (v : ℕ) (N B : Finset ℕ) (path : List ℕ) (p : Plan) (t : RT) :
    (applyPlan v N B path p t).size ≤ t.size + planCost p := by
  unfold applyPlan
  rw [toRT_size]
  have h1 := applyRun_nsz_le v p path (analyze B t)
  have h2 := analyze_nsz_le B t
  omega

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealC` -/

section

/-!
# Size bounds (P1), part 9: the cost of the plans of `introPlans`

For a run tree `T` all of whose labels have at most `b` vertices, every plan `pl` of `introPlans v N T` satisfies
`planCost pl ≤ leaves T + b + 3` (`planCost_le_of_mem_introPlans`): a region plan has at most `leaves T` `endAt`'s
(`wcost_le_leaves`) and a new branch has a chain of at most `|S| + 1` sets (`allChains_chain_length_le`).
`leaves` and the labels are invariant under `DomC` (`DomC.leaves_eq`, `DomC.LB`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

/-! ## labels -/

mutual
/-- Every label has at most `b` vertices. -/
def LB (b : ℕ) : CT → Prop
  | node S _ ks => S.card ≤ b ∧ LBL b ks
def LBL (b : ℕ) : List CT → Prop
  | [] => True
  | k :: ks => LB b k ∧ LBL b ks
end

theorem LBL_iff {b : ℕ} : ∀ {ks : List CT}, LBL b ks ↔ ∀ k ∈ ks, LB b k
  | [] => by simp [LBL]
  | k :: ks => by simp [LBL, LBL_iff (ks := ks)]

theorem LB.kids {b : ℕ} {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : LB b (node S y ks)) :
    ∀ k ∈ ks, LB b k := LBL_iff.1 h.2

theorem LB.of_good {B : Finset ℕ} : ∀ {t : CT}, Good B t → LB B.card t := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro hg
    exact ⟨Finset.card_le_card hg.label_sub, LBL_iff.2 fun k hk => ih k hk (hg.kids k hk)⟩

/-! ## `DomC` preserves shape -/

mutual
theorem DomC.leaves_eq_rec : ∀ {a b : CT}, DomC a b → leaves a = leaves b
  | node S y ks, node S' y' ks', h => by
    have hl := DomCL.length_eq h.2.2
    have hs := DomCL.leavesL_eq_rec h.2.2
    simp only [leaves]
    have : ks.isEmpty = ks'.isEmpty := by
      cases ks <;> cases ks' <;> simp_all
    rw [this, hs]
theorem DomCL.leavesL_eq_rec : ∀ {a b : List CT}, DomCL a b → leavesL a = leavesL b
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by simp only [leavesL, DomC.leaves_eq_rec h.1, DomCL.leavesL_eq_rec h.2]
end

theorem DomC.leaves_eq_pair : (type_of% @DomC.leaves_eq_rec) ∧ (type_of% @DomCL.leavesL_eq_rec) :=
  ⟨@DomC.leaves_eq_rec, @DomCL.leavesL_eq_rec⟩

theorem DomC.leaves_eq : type_of% @DomC.leaves_eq_rec := DomC.leaves_eq_pair.1

mutual
theorem DomC.LB_iff_rec : ∀ {a c : CT} {b : ℕ}, DomC a c → (LB b a ↔ LB b c)
  | node S y ks, node S' y' ks', b, h => by
    simp only [LB]
    rw [h.1, DomCL.LBL_iff_rec h.2.2]
theorem DomCL.LBL_iff_rec : ∀ {a c : List CT} {b : ℕ}, DomCL a c → (LBL b a ↔ LBL b c)
  | [], [], _, _ => Iff.rfl
  | k :: ks, k' :: ks', b, h => by
    simp only [LBL]
    rw [DomC.LB_iff_rec h.1, DomCL.LBL_iff_rec h.2]
end

theorem DomC.LB_iff_pair : (type_of% @DomC.LB_iff_rec) ∧ (type_of% @DomCL.LBL_iff_rec) :=
  ⟨@DomC.LB_iff_rec, @DomCL.LBL_iff_rec⟩

theorem DomC.LB_iff : type_of% @DomC.LB_iff_rec := DomC.LB_iff_pair.1

/-! ## leaves -/

theorem leaves_le_of_mem {S : Finset ℕ} {y : List ℕ} {ks : List CT} {k : CT} (hk : k ∈ ks) :
    leaves k ≤ leaves (node S y ks) := by
  have hne : ks ≠ [] := List.ne_nil_of_mem hk
  rw [leaves_node_ne_nil _ _ _ hne]
  have : ∀ ks' : List CT, k ∈ ks' → leaves k ≤ leavesL ks' := by
    intro ks'
    induction ks' with
    | nil => simp
    | cons a l ih =>
      intro h
      simp only [leavesL]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ih h; omega
  exact this ks hk

theorem leavesL_le_leaves (S : Finset ℕ) (y : List ℕ) (ks : List CT) : leavesL ks ≤ leaves (node S y ks) := by
  by_cases h : ks = []
  · subst h; simp [leavesL]
  · rw [leaves_node_ne_nil _ _ _ h]

/-- **A well-formed characteristic has at most `|B| + 1` leaf runs.** -/
theorem Wf.leaves_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) : leaves t ≤ B.card + 1 := by
  by_cases hk : t.kids = []
  · have : leaves t = 1 := by
      cases t with
      | node S y ks => simp only [kids] at hk; subst hk; exact leaves_node_nil _ _
    omega
  · have := leaves_le_of_kids_ne_nil (B := B) t h.good h.conn hk
    have h2 : (t.verts \ t.S).card ≤ B.card := by
      rw [← h.verts_eq]; exact Finset.card_le_card Finset.sdiff_subset
    omega

/-! ## `wcost ≤ leaves` -/

mutual
theorem wcost_le_leaves_rec (v : ℕ) : ∀ (lo : ℕ) (t : CT), ∀ x ∈ winPlans v lo t, wcost x.1 ≤ leaves t
  | lo, node S y ks, x, hx => by
    simp only [winPlans, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨f, _, rfl⟩ | ⟨f, _, rfl⟩) | ⟨combo, hcombo, rfl⟩
    · simp only [wcost]; exact leaves_pos _
    · simp only [wcost]; exact leaves_pos _
    · simp only [wcost]
      exact le_trans (kidChoices_wcost_le_rec v ks combo hcombo) (leavesL_le_leaves S y ks)
theorem kidChoices_wcost_le_rec (v : ℕ) : ∀ (ks : List CT), ∀ combo ∈ kidChoices v ks,
    wcostL (combo.map (·.1)) ≤ leavesL ks
  | [], combo, h => by
    simp only [kidChoices, List.mem_singleton] at h; subst h; simp [wcostL, leavesL]
  | k :: ks, combo, h => by
    simp only [kidChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨o, ho, combo', hcombo', rfl⟩ := h
    have h1 := kidChoices_wcost_le_rec v ks combo' hcombo'
    have h2 : wcostO o.1 ≤ leaves k := by
      rcases List.mem_cons.1 ho with rfl | ho
      · simp [wcostO]
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
        simpa [wcostO] using wcost_le_leaves_rec v 0 k p hp
    simp only [List.map_cons, wcostL, leavesL]
    omega
end

theorem wcost_le_leaves_pair : (type_of% @wcost_le_leaves_rec) ∧ (type_of% @kidChoices_wcost_le_rec) :=
  ⟨@wcost_le_leaves_rec, @kidChoices_wcost_le_rec⟩

theorem wcost_le_leaves : type_of% @wcost_le_leaves_rec := wcost_le_leaves_pair.1

theorem chainsGo_chain_length_le (cands : List (Finset ℕ)) : ∀ (fuel : ℕ) (bound : Finset ℕ)
    (chain : List (Finset ℕ)), ∀ x ∈ chainsGo cands fuel bound chain, x.1.length ≤ chain.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_map] at hx
    obtain ⟨M, _, rfl⟩ := hx
    simp
  | succ f ih =>
    intro bound chain x hx
    simp only [chainsGo, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨M, _, rfl⟩ | ⟨X, _, hx⟩
    · simp
    · have := ih X (chain ++ [X]) x hx
      simp only [List.length_append, List.length_singleton] at this
      omega

theorem allChains_chain_length_le (S N : Finset ℕ) : ∀ x ∈ allChains S N, x.1.length ≤ S.card + 1 := by
  intro x hx
  unfold allChains at hx
  have := chainsGo_chain_length_le _ _ _ _ x hx
  simpa using this

theorem planCost_wtop_le (v : ℕ) (t : CT) : ∀ x ∈ wtopPlans v t, planCost x.1 ≤ leaves t + 1 := by
  intro x hx
  cases t with
  | node S y ks =>
    simp only [wtopPlans, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with (⟨p, hp, rfl⟩ | ⟨f, _, p, hp, rfl⟩) | ⟨f, _, p, hp, rfl⟩
    · have := wcost_le_leaves v 0 _ p hp
      simp only [planCost]; simp; omega
    · have := wcost_le_leaves v f _ p hp
      simp only [planCost]; simp; omega
    · have := wcost_le_leaves v (f + 1) _ p hp
      simp only [planCost]; simp; omega

theorem planCost_att_le (v : ℕ) (N : Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    ∀ x ∈ attachPlans v N (node S y ks), planCost x.1 ≤ S.card + 3 := by
  intro x hx
  simp only [attachPlans, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map] at hx
  obtain ⟨⟨chain, M⟩, hcm, hx⟩ := hx
  have hc := allChains_chain_length_le S N _ hcm
  simp only at hc
  rcases hx with (rfl | ⟨f, _, rfl⟩) | ⟨f, _, rfl⟩ <;> simp only [planCost] <;> simp <;> omega

theorem introKids_planCost_le (v : ℕ) (N S : Finset ℕ) (y : List ℕ) (U : ℕ) :
    ∀ (ks pre : List CT), (∀ k ∈ ks, ∀ x ∈ introPlans v N k, planCost x.2.1 ≤ U) →
      ∀ x ∈ introKids v N S y pre ks, planCost x.2.1 ≤ U
  | [], _, _, x, hx => by simp [introKids] at hx
  | k :: post, pre, h, x, hx => by
    simp only [introKids, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · exact h k (by simp) r hr
    · exact introKids_planCost_le v N S y U post (pre ++ [k]) (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) x hx

/-- **The plans of `introPlans` are cheap.** -/
theorem planCost_le_of_mem_introPlans (v : ℕ) (N : Finset ℕ) {b : ℕ} :
    ∀ (T : CT), LB b T → ∀ x ∈ introPlans v N T, planCost x.2.1 ≤ leaves T + b + 3 := by
  intro T
  induction T using CT.ind with
  | h S y ks ih =>
    intro hl x hx
    simp only [introPlans, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with (⟨p, ⟨hp, -⟩, rfl⟩ | hx) | hx
    · have := planCost_wtop_le v (node S y ks) p hp
      simp only; omega
    · split_ifs at hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        have := planCost_att_le v N S y ks p hp
        have := hl.1
        simp only; omega
      · simp at hx
    · refine introKids_planCost_le v N S y _ ks [] ?_ x hx
      intro k hk x' hx'
      have := ih k hk (hl.kids k hk) x' hx'
      have := leaves_le_of_mem (S := S) (y := y) hk
      omega

end CT

end Lax689794Proofs.Chars

end

end SourceModule62

-- Lax689794Proofs.Size.Tables
section SourceModule63

/-! ### `Lax689794Proofs.Chars.TablesIntroA` -/

/-!
# `introC` preserves well-formedness (work package C6a, part 2): the region results

`WinR`/`KidR` results (the replacement subtrees of a region `W`) are `Loc`, connected, and add exactly the new vertex
`v` to the vertex set (`winR_aux`, `kidR_aux`).
-/

/-! ## `Loc` is monotone in the boundary -/

/-! ## splits -/

/-! ## the region results -/

/-! ### `Lax689794Proofs.Chars.TablesIntroB` -/

/-!
# `introC` preserves well-formedness (part 3): new branches, top plans, and the whole of `IR`
-/

/-! ### `Lax689794Proofs.Chars.Tables` -/

section

/-!
# `tables_wf` (work package C6a) and the unconditional table-size bounds

* `introC_wf` : introducing a new vertex `v ∉ B` keeps characteristics well-formed (`Wf B kmax → Wf (insert v B) kmax`),
  via the description `IR` of the results and `ir_aux` (`TablesIntroB`), then `good_norm`/`conn_norm`/`verts_norm`.
* `tables_wf`, `tablesWf : TablesWf` (the hypothesis of `CountTables`), and the unconditional
  `tables_length_le'`, `tables_length_le_of_width'`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem CT.introC_wf {B : Finset ℕ} {kmax v : ℕ} {N : Finset ℕ} {a c : CT} (hvB : v ∉ B) (ha : Wf B kmax a)
    (hc : c ∈ introC kmax v N a) : Wf (insert v B) kmax c := by
  obtain ⟨r, hr, rfl, hk⟩ := mem_introC.1 hc
  have hv : v ∉ verts a := by rw [ha.verts_eq]; exact hvB
  obtain ⟨lr, cr, vr, -, -⟩ := ir_aux v B hvB N hr (loc_of_good a ha.good) ha.conn hv
  refine ⟨?_, good_norm r lr cr, conn_norm r cr, hk⟩
  rw [verts_norm]
  ext u
  rw [Finset.mem_insert, vr, ha.verts_eq]

theorem wf_start (kmax : ℕ) : CT.Wf ∅ kmax CT.start := by
  refine ⟨by simp [CT.start, verts, vertsL], ?_, ?_, by simp [CT.start, maxEntry, maxEntryL]⟩
  · refine ⟨Finset.Subset.refl _, typical_singleton 0, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [CT.start, GoodL]
  · simp [CT.start, Conn, ConnL]

/-- **The table entries are well-formed characteristics of the bag.** -/
theorem tables_wf {adj : Adj} {k : ℕ} : ∀ {nt : NT}, nt.Good adj → ∀ c ∈ tables adj k nt,
    CT.Wf nt.bag (k + 1) c
  | .leaf, _, c, hc => by
    simp only [tables, List.mem_singleton] at hc
    subst hc
    exact wf_start _
  | .forget x c, hg, q, hq => by
    simp only [tables, forgetTable, List.mem_dedup, List.mem_map] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    exact CT.forgetC_wf (tables_wf hg.2 q0 hq0)
  | .join a b, hg, q, hq => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    simp only [tables, joinTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨ca, hca, cb, hcb, hq⟩ := hq
    have h1 := tables_wf hga ca hca
    have h2 := tables_wf hgb cb hcb
    rw [← hab] at h2
    exact CT.joinC_wf h1 h2 hq
  | .intro v c, hg, q, hq => by
    obtain ⟨hvB, -, -, hgc⟩ := hg
    simp only [tables, introTable, List.mem_dedup, List.mem_flatMap] at hq
    obtain ⟨q0, hq0, hq⟩ := hq
    exact CT.introC_wf hvB (tables_wf hgc q0 hq0) hq

/-- The hypothesis of the counting results holds. -/
theorem tablesWf : TablesWf := fun hg c hc => tables_wf hg c hc

/-- If a nice tree has width `≤ l`, every table of it is small (unconditional). -/
theorem tables_length_le_of_width' {adj : Adj} {k l : ℕ} {nt : NT} (hg : nt.Good adj) (hw : nt.toRT.Width l) :
    (tables adj k nt).length ≤ charBound (l + 1) (k + 1) :=
  tables_length_le_of_width tablesWf hg hw

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.Tables` -/

section

/-!
# Size bounds (P1), part 4: table sizes, with the intermediate (pre-`dedup`) lists

`x := k + 2`.  For a good nice tree `nt` all of whose bags have at most `k + 2` vertices:

* `tables_length_le_pow`  : `|tables adj k nt| ≤ 2^(96 x^3)` (`tables` is duplicate-free, so this is the counting bound);
* `introC_length_le`     : `|introC (k+1) v N t| ≤ 2^(64 (b + k + 3)^3)` for `t ∈ tables adj k c`, `b = |c.bag|`;
* `forgetTable_pre_le`, `introTable_pre_le`, `joinTable_pre_le` : the lists *before* `dedup` are at most `2^(2000 x^3)`
  (the quadratic `dedup` then costs at most `2^(4000 x^3)` comparisons).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem pow_mul_pow_le' {a b d : ℕ} (h : a + b ≤ d) : 2 ^ a * 2 ^ b ≤ 2 ^ d := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) h

/-- Width hereditary along the children. -/
theorem NT.width_intro {v : ℕ} {c : NT} {w : ℕ} (h : (NT.intro v c).toRT.Width w) : c.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem NT.width_forget {v : ℕ} {c : NT} {w : ℕ} (h : (NT.forget v c).toRT.Width w) : c.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem NT.width_join_left {a b : NT} {w : ℕ} (h : (NT.join a b).toRT.Width w) : a.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem NT.width_join_right {a b : NT} {w : ℕ} (h : (NT.join a b).toRT.Width w) : b.toRT.Width w := by
  intro X hX
  exact h X (by simp [NT.toRT, RT.bags, RT.bagsL, hX])

theorem introC_length_le_plans (kmax v : ℕ) (N : Finset ℕ) (t : CT) :
    (introC kmax v N t).length ≤ (introPlans v N t).length := by
  unfold introC
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem exp_le_96 (k : ℕ) : 16 * (k + 2 + 1) ^ 2 * (k + 2 + (k + 1) + 2) ≤ 96 * (k + 2) ^ 3 := by
  nlinarith [sq_nonneg k, Nat.zero_le k]

theorem charBound_tables_le (k : ℕ) : charBound (k + 2) (k + 1) ≤ 2 ^ (96 * (k + 2) ^ 3) := by
  unfold charBound
  exact Nat.pow_le_pow_right (by norm_num) (exp_le_96 k)

theorem tables_length_le_pow {adj : Adj} {k : ℕ} {nt : NT} (hg : nt.Good adj) (hw : nt.toRT.Width (k + 1)) :
    (tables adj k nt).length ≤ 2 ^ (96 * (k + 2) ^ 3) := by
  have := tables_length_le_of_width' (k := k) hg hw
  exact le_trans this (charBound_tables_le k)

theorem introC_length_le {k v : ℕ} {N B : Finset ℕ} {t : CT} (hB : B.card ≤ k + 2) (hw : t.Wf B (k + 1)) :
    (introC (k + 1) v N t).length ≤ 2 ^ (1728 * (k + 2) ^ 3) := by
  refine le_trans (introC_length_le_plans _ _ _ _) (le_trans (introPlans_length_le hw) ?_)
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : B.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
  have h2 : (B.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
  calc 64 * (B.card + (k + 1) + 2) ^ 3 ≤ 64 * (3 * (k + 2)) ^ 3 := Nat.mul_le_mul_left _ h2
    _ = 1728 * (k + 2) ^ 3 := by ring

theorem joinC_length_le_k {k : ℕ} {B : Finset ℕ} {a b : CT} (hB : B.card ≤ k + 2) (ha : a.Wf B (k + 1))
    (hb : b.Wf B (k + 1)) : (joinC (k + 1) a b).length ≤ 2 ^ (432 * (k + 2) ^ 3) := by
  refine le_trans (joinC_length_le ha hb) (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 : B.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
  have h2 : (B.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
  calc 16 * (B.card + (k + 1) + 2) ^ 3 ≤ 16 * (3 * (k + 2)) ^ 3 := Nat.mul_le_mul_left _ h2
    _ = 432 * (k + 2) ^ 3 := by ring

/-- The introduce step before `dedup`. -/
theorem introTable_pre_le {adj : Adj} {k v : ℕ} {c : NT} (hg : c.Good adj) (hw : c.toRT.Width (k + 1))
    (N : Finset ℕ) :
    ((tables adj k c).flatMap (CT.introC (k + 1) v N)).length ≤ 2 ^ (1824 * (k + 2) ^ 3) := by
  have hB : c.bag.card ≤ k + 2 := bag_card_le_of_width hw
  have h1 := tables_length_le_pow hg hw
  refine le_trans (length_flatMap_le (n := 2 ^ (1728 * (k + 2) ^ 3)) ?_) ?_
  · intro t ht
    exact introC_length_le hB (tables_wf hg t ht)
  · refine le_trans (Nat.mul_le_mul_right _ h1) ?_
    exact pow_mul_pow_le' (by omega)

end Lax689794Proofs.Chars

end

end SourceModule63

-- Lax689794Proofs.Size.Cells
section SourceModule64

/-!
# Size bounds (P1), part 6: the size of a characteristic (its cons-tree)

`CT.vsz` is the number of cells of the cons-tree view of a characteristic used by the machine
(`encCT (node S y ks) = cons (list S) (cons (list y) (list of kids))`, a list of length `n` having `2n + 1` cells).
`RB b Y t` says every run has a label of at most `b` vertices and a sequence of at most `Y` entries; then
`vsz t + 1 ≤ count t · (2b + 2Y + 6)` (`vsz_le`).  A `Wf B kmax` characteristic has `count ≤ (2|B|+2)^2`, `Y = 2 kmax + 1`,
so its size is `≤ (2|B|+2)^2 (2|B| + 4 kmax + 8)`, a polynomial in `k` (`Wf.vsz_le`, `tables_vsz_le`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

namespace CT

mutual
/-- Number of cells of the cons-tree view of a characteristic (mirrors `Val.size (encCT t)` of `Machine.lean`). -/
def vsz : CT → ℕ
  | node S y ks => (2 * S.card + 1) + ((2 * y.length + 1) + vszL ks + 1) + 1
def vszL : List CT → ℕ
  | [] => 1
  | k :: ks => vsz k + vszL ks + 1
end

mutual
/-- Every run has at most `b` label vertices and at most `Y` sequence entries. -/
def RB (b Y : ℕ) : CT → Prop
  | node S y ks => S.card ≤ b ∧ y.length ≤ Y ∧ RBL b Y ks
def RBL (b Y : ℕ) : List CT → Prop
  | [] => True
  | k :: ks => RB b Y k ∧ RBL b Y ks
end

theorem RBL_iff {b Y : ℕ} : ∀ {ks : List CT}, RBL b Y ks ↔ ∀ k ∈ ks, RB b Y k
  | [] => by simp [RBL]
  | k :: ks => by simp [RBL, RBL_iff (ks := ks)]

theorem RB.of_good {B : Finset ℕ} {kmax : ℕ} : ∀ {t : CT}, Good B t → maxEntry t ≤ kmax →
    RB B.card (2 * kmax + 1) t := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro hg hm
    obtain ⟨hgk, hmk⟩ := kids_good hg hm
    refine ⟨Finset.card_le_card hg.label_sub, y_length_le hg hm, RBL_iff.2 fun k hk => ih k hk (hgk k hk) (hmk k hk)⟩

theorem vsz_le {b Y : ℕ} : ∀ {t : CT}, RB b Y t → t.vsz + 1 ≤ count t * (2 * b + 2 * Y + 6) := by
  intro t
  induction t using CT.ind with
  | h S y ks ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h
    have hk : ∀ k ∈ ks, RB b Y k := RBL_iff.1 h3
    have hL : ∀ ks' : List CT, (∀ k ∈ ks', RB b Y k) → (∀ k ∈ ks', k.vsz + 1 ≤ count k * (2 * b + 2 * Y + 6)) →
        vszL ks' ≤ 1 + countL ks' * (2 * b + 2 * Y + 6) := by
      intro ks'
      induction ks' with
      | nil => intro _ _; simp [vszL, countL]
      | cons k ks'' ihl =>
        intro hh1 hh2
        have := ihl (fun k' hk' => hh1 k' (List.mem_cons_of_mem _ hk'))
          (fun k' hk' => hh2 k' (List.mem_cons_of_mem _ hk'))
        have h0 := hh2 k (by simp)
        simp only [vszL, countL]
        nlinarith
    have := hL ks hk (fun k hk' => ih k hk' (hk k hk'))
    simp only [vsz, count]
    nlinarith

theorem count_mul_le {b Y : ℕ} {t : CT} (h : RB b Y t) : t.vsz ≤ count t * (2 * b + 2 * Y + 6) := by
  have := vsz_le h; omega

/-- **The size of a well-formed characteristic.** -/
theorem Wf.vsz_le {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : Wf B kmax t) :
    t.vsz ≤ runBound B.card * (2 * B.card + 2 * (2 * kmax + 1) + 6) :=
  le_trans (count_mul_le (RB.of_good h.good h.bounded)) (Nat.mul_le_mul_right _ h.count_le)

theorem runBound_mul_le (k : ℕ) : runBound (k + 2) * (2 * (k + 2) + 2 * (2 * (k + 1) + 1) + 6) ≤ 128 * (k + 2) ^ 3 := by
  unfold runBound
  nlinarith [Nat.zero_le k, sq_nonneg k]

/-- The size of every entry of every table is `≤ 128 (k+2)^3` (bags have at most `k + 2` vertices). -/
theorem tables_vsz_le {adj : Adj} {k : ℕ} {nt : NT} (hg : nt.Good adj) (hw : nt.toRT.Width (k + 1)) :
    ∀ c ∈ tables adj k nt, c.vsz ≤ 128 * (k + 2) ^ 3 := by
  intro c hc
  have hB : nt.bag.card ≤ k + 2 := bag_card_le_of_width hw
  have h := (tables_wf hg c hc).vsz_le
  refine le_trans h (le_trans ?_ (runBound_mul_le k))
  have h1 : runBound nt.bag.card ≤ runBound (k + 2) := by
    unfold runBound; exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul h1 (by omega)

end CT

end Lax689794Proofs.Chars

end SourceModule64

-- Lax689794Proofs.Size.Statements
section SourceModule66

/-! ### `Lax689794Proofs.Size.RealD` -/

section

/-!
# Size bounds (P1), part 10: sizes of real trees (3): merging, `realIntro`, `realJoin`

* `mergeChain_chsz_le` : merging two chains along a lattice path produces a chain of size `≤ chsz na + chsz nb`
  (at most `|na| + |nb| - 1` nodes, and each junk subtree is taken at most once: the first-visit indices along a
  monotone path are distinct);
* `mergeAR_nsz_le`, `mergeReal_size_le` : `(mergeReal B ta tb target).size ≤ ta.size + tb.size`;
* `realJoin_size_le`, `realIntro_size_le`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## lattice chains -/

theorem chain_len_le : ∀ (P : List (ℕ × ℕ)) (p : ℕ × ℕ), (p :: P).IsChain LStep →
    ∀ x ∈ (p :: P).getLast?, (p :: P).length + p.1 + p.2 ≤ x.1 + x.2 + 1
  | [], p, _, x, hx => by
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx; simp; omega
  | q :: P, p, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    have h1 := chain_len_le P q h.2 x (by simpa using hx)
    have h2 : p.1 + p.2 + 1 ≤ q.1 + q.2 := by
      rcases h.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    simp only [List.length_cons] at h1 ⊢
    omega

/-- The path of an `IsLatticePath` has at most `|a| + |b|` elements (more precisely `|a|+|b|-1`). -/
theorem IsLatticePath.length_le {a b : List ℕ} {P : List (ℕ × ℕ)} (h : IsLatticePath a b P) :
    P.length ≤ (a.length - 1) + (b.length - 1) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases P with
  | nil => simp at h1
  | cons p P =>
    have hp : p = (0, 0) := by simpa using h1
    subst hp
    have := chain_len_le P (0, 0) h3 (a.length - 1, b.length - 1) h2
    simp only at this
    omega

/-! ## the junk budget along a path -/

def CNode.junkAt (ns : List CNode) (i : ℕ) : ℕ := (ns.map CNode.jsz).getD i 0

theorem jsz_getD (ns : List CNode) (i : ℕ) : (ns.getD i ⟨∅, []⟩).jsz = CNode.junkAt ns i := by
  unfold CNode.junkAt
  by_cases hi : i < ns.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [CNode.jsz]

/-- `A n = Σ_{i<n} junkAt ns i`. -/
def junkPre (ns : List CNode) (n : ℕ) : ℕ := ((ns.map CNode.jsz).take n).sum

theorem junkPre_succ (ns : List CNode) (n : ℕ) : junkPre ns (n + 1) = junkPre ns n + CNode.junkAt ns n := by
  unfold junkPre CNode.junkAt
  set l := ns.map CNode.jsz
  by_cases hn : n < l.length
  · rw [List.take_add_one, List.getElem?_eq_getElem hn]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact List.sum_take_succ l n hn
  · have h1 : l.take (n + 1) = l.take n := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [h1, List.getD_eq_default _ _ (by omega)]
    simp

theorem junkPre_le (ns : List CNode) (n : ℕ) : junkPre ns n ≤ (ns.map CNode.jsz).sum := by
  unfold junkPre
  have := congrArg List.sum (List.take_append_drop n (ns.map CNode.jsz))
  rw [List.sum_append] at this
  omega

theorem mergeChain_jsz (na nb : List CNode) : ∀ (P : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (match prev with | none => P.IsChain LStep | some p => (p :: P).IsChain LStep) →
    ((mergeChain na nb prev P).map CNode.jsz).sum + junkPre na (prev.elim 0 (fun p => p.1 + 1)) +
      junkPre nb (prev.elim 0 (fun p => p.2 + 1)) ≤ (na.map CNode.jsz).sum + (nb.map CNode.jsz).sum
  | [], prev, _ => by
    have h1 := junkPre_le na (prev.elim 0 (fun p => p.1 + 1))
    have h2 := junkPre_le nb (prev.elim 0 (fun p => p.2 + 1))
    simp only [mergeChain, List.map_nil, List.sum_nil]
    omega
  | (i, j) :: rest, prev, hc => by
    have hrest : (match some (i, j) with | none => rest.IsChain LStep | some p => (p :: rest).IsChain LStep) := by
      rcases prev with _ | p
      · simpa using hc
      · simp only [] at hc ⊢
        rw [List.isChain_cons_cons] at hc
        exact hc.2
    have ih := mergeChain_jsz na nb rest (some (i, j)) hrest
    simp only [Option.elim] at ih
    have hA := junkPre_succ na i
    have hB := junkPre_succ nb j
    have hia := jsz_getD na i
    have hjb := jsz_getD nb j
    unfold CNode.jsz at hia hjb
    simp only [mergeChain, List.map_cons, List.sum_cons, CNode.jsz, List.map_append, List.sum_append]
    rcases prev with _ | ⟨p, q⟩
    · simp only [Option.elim, if_true, junkPre, List.take_zero, List.sum_nil]
      omega
    · simp only [] at hc
      rw [List.isChain_cons_cons] at hc
      have hL := hc.1
      simp only [LStep] at hL
      simp only [Option.elim]
      rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> simp at hia hjb ⊢ <;> omega

theorem mergeChain_length' (na nb : List CNode) : ∀ (P : List (ℕ × ℕ)) (prev : Option (ℕ × ℕ)),
    (mergeChain na nb prev P).length = P.length
  | [], _ => by simp [mergeChain]
  | (i, j) :: rest, prev => by
    simp only [mergeChain, List.length_cons, mergeChain_length' na nb rest]

theorem mergeChain_chsz_le {na nb : List CNode} {P : List (ℕ × ℕ)}
    (hP : IsLatticePath (na.map fun n => n.bag.card) (nb.map fun n => n.bag.card) P) :
    chsz (mergeChain na nb none P) ≤ chsz na + chsz nb := by
  have hlen := hP.length_le
  simp only [List.length_map] at hlen
  have hne : P ≠ [] := by
    intro h; have := hP.1; simp [h] at this
  have h1 := mergeChain_jsz na nb P none (show P.IsChain LStep from hP.2.2)
  simp only [Option.elim, junkPre, List.take_zero, List.sum_nil, add_zero] at h1
  have hl : (mergeChain na nb none P).length = P.length := mergeChain_length' _ _ _ _
  have hpos : 0 < P.length := List.length_pos_iff.2 hne
  unfold chsz
  rw [hl]
  omega

mutual
theorem mergeAR_nsz_le_rec : ∀ (a b : AR) (c : CT) (r : AR), mergeAR a b c = some r → r.nsz ≤ a.nsz + b.nsz
  | .run S na ka, .run S' nb kb, .node S'' ty tk, r, h => by
    simp only [mergeAR] at h
    split at h
    · simp at h
    · rename_i path hp
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := mergeKids_nszL_le_rec ka kb tk ks hks
      have h2 := mergeChain_chsz_le (findPath_spec hp).1
      simp only [AR.nsz]
      omega
theorem mergeKids_nszL_le_rec : ∀ (ka kb : List AR) (tk : List CT) (ks : List AR),
    mergeKids ka kb tk = some ks → AR.nszL ks ≤ AR.nszL ka + AR.nszL kb
  | [], [], [], ks, h => by
    simp only [mergeKids, Option.some.injEq] at h; subst h; simp [AR.nszL]
  | a :: as, b :: bs, t :: ts, ks, h => by
    simp only [mergeKids] at h
    obtain ⟨r, hr, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h2
    have h1 := mergeAR_nsz_le_rec a b t r hr
    have h3 := mergeKids_nszL_le_rec as bs ts l hl
    simp only [AR.nszL]
    omega
  | [], [], _ :: _, _, h => by simp [mergeKids] at h
  | [], _ :: _, _, _, h => by simp [mergeKids] at h
  | _ :: _, [], _, _, h => by simp [mergeKids] at h
  | _ :: _, _ :: _, [], _, h => by simp [mergeKids] at h
end

theorem mergeAR_nsz_le_pair : (type_of% @mergeAR_nsz_le_rec) ∧ (type_of% @mergeKids_nszL_le_rec) :=
  ⟨@mergeAR_nsz_le_rec, @mergeKids_nszL_le_rec⟩

theorem mergeAR_nsz_le : type_of% @mergeAR_nsz_le_rec := mergeAR_nsz_le_pair.1

/-- **`mergeReal` produces a tree of at most `|ta| + |tb|` nodes.** -/
theorem mergeReal_size_le {B : Finset ℕ} {ta tb t : RT} {target : CT} (h : mergeReal B ta tb target = some t) :
    t.size ≤ ta.size + tb.size := by
  unfold mergeReal at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [toRT_size]
  have h1 := mergeAR_nsz_le _ _ _ r hr
  have h2 := analyze_nsz_le B ta
  have h3 := analyze_nsz_le B tb
  omega

theorem realJoin_size_le {kmax : ℕ} {B : Finset ℕ} {ta tb t : RT} {target : CT}
    (h : realJoin kmax B ta tb target = some t) : t.size ≤ ta.size + tb.size := by
  unfold realJoin at h
  obtain ⟨d, -, hd⟩ := Option.bind_eq_some_iff.1 h
  exact mergeReal_size_le hd

/-- **`realIntro` adds at most `leaves + b + 3` nodes** (`b` bounds the labels of the characteristic of `t`). -/
theorem realIntro_size_le {kmax v : ℕ} {N B : Finset ℕ} {t t' : RT} {target : CT} {b : ℕ}
    (hb : LB b (t.char B)) (h : realIntro kmax v N B t target = some t') :
    t'.size ≤ t.size + (leaves (t.char B) + b + 3) := by
  unfold realIntro at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some hr
  have h1 := applyPlan_size_le v N B r.1 r.2.1 t
  have h2 := planCost_le_of_mem_introPlans v N (b := b) (t.char B) hb r hmem
  omega

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealE` -/

section

/-!
# Size bounds (P1), part 11: `extract_size_le`

For a good nice tree `nt` whose bags have at most `k + 2` vertices (`nt.toRT.Width (k + 1)`), every real tree returned by
`extract adj k nt c` has at most `(2k + 8) · |nt|` nodes: a leaf gives 1 node, a forget node none, an introduce node at
most `leaves + b + 3 ≤ 2k + 8` (region cuts + new branch), a join node adds the sizes (`mergeReal_size_le`).

**Repair of `Machine.lean`'s `extract_size_le`**: the hypothesis `nt.toRT.Width (k + 1)` is needed (otherwise the bags,
hence `b`, are unbounded); the constant `4 * (k + 3)` is kept as a corollary (`extract_size_le`) since `2k + 8 ≤ 4(k+3)`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem extract_size_aux {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) :
    ∀ {nt : NT}, nt.Good adj → nt.under ⊆ W → nt.toRT.Width (k + 1) → ∀ c ∈ tables adj k nt,
      ∀ t, extract adj k nt c = some t → t.size ≤ (2 * k + 8) * nt.size
  | .leaf, _, _, _, c, hc, t, ht => by
    simp only [extract, Option.some.injEq] at ht
    subst ht
    simp [size_node', NT.size]
  | .forget x c, hg, hW, hw, q, hq, t, ht => by
    simp only [extract] at ht
    obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
    by_cases he : CT.forgetC x q1 = q
    · simp only [he, if_true] at hf
      have := extract_size_aux hs hg.2 hW (NT.width_forget hw) q1 hq1 t hf
      simp only [NT.size]
      nlinarith
    · simp [he] at hf
  | .join a b, hg, hW, hw, q, hq, t, ht => by
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
    have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
    simp only [extract] at ht
    obtain ⟨ca, hca, hf⟩ := findSome_sound ht
    obtain ⟨cb, hcb, hf'⟩ := findSome_sound hf
    by_cases he : q ∈ CT.joinC (k + 1) ca cb
    · simp only [he, if_true] at hf'
      rcases hea : extract adj k a ca with _ | ta
      · simp [hea] at hf'
      rcases heb : extract adj k b cb with _ | tb
      · simp [hea, heb] at hf'
      simp only [hea, heb, Option.bind_some] at hf'
      have h1 := extract_size_aux hs hga hWa (NT.width_join_left hw) ca hca ta hea
      have h2 := extract_size_aux hs hgb hWb (NT.width_join_right hw) cb hcb tb heb
      have h3 := realJoin_size_le hf'
      simp only [NT.size]
      nlinarith
    · simp [he] at hf'
  | .intro v c, hg, hW, hw, q, hq, t, ht => by
    have hgc := hg.2.2.2
    have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
    have hwc := NT.width_intro hw
    have hB : c.bag.card ≤ k + 2 := bag_card_le_of_width hwc
    simp only [extract] at ht
    obtain ⟨q1, hq1, hf⟩ := findSome_sound ht
    by_cases he : q ∈ CT.introC (k + 1) v (nbrs adj v c.bag) q1
    · simp only [he, if_true] at hf
      rcases hea : extract adj k c q1 with _ | t0
      · simp [hea] at hf
      simp only [hea, Option.bind_some] at hf
      have ih := extract_size_aux hs hgc hWc hwc q1 hq1 t0 hea
      obtain ⟨-, hsp⟩ := extract_all hs hgc hWc q1 hq1
      obtain ⟨-, d0⟩ := hsp t0 hea
      have hwf := tables_wf hgc q1 hq1
      have hLB : LB c.bag.card (t0.char c.bag) :=
        (DomC.LB_iff d0).2 (LB.of_good hwf.good)
      have hl : leaves (t0.char c.bag) ≤ c.bag.card + 1 := by
        rw [d0.leaves_eq]; exact hwf.leaves_le
      have h3 := realIntro_size_le hLB hf
      simp only [NT.size]
      nlinarith
    · simp [he] at hf

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.RealF` -/

section

/-!
# Size bounds (P1), part 13: cell sizes of real trees, and the final `extract` bounds

`rvsz` is the number of cells of the cons-tree view of a real tree
(`encRT (node X ks) = cons (list X) (list of kids)`); if all bags have at most `β` vertices,
`vsz t + 1 ≤ size t · (2β + 4)` (`rvsz_le`).  Combined with `extract_size_aux` and the width `≤ k` of the extracted
trees (`extract_all`), `extract_vsz_le` bounds the cell size of `extract`'s result by
`(2k + 8)(2k + 6) · |nt|`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

mutual
/-- Number of cells of the cons-tree view of a real tree. -/
def rvsz : RT → ℕ
  | .node X ks => (2 * X.card + 1) + rvszL ks + 1
def rvszL : List RT → ℕ
  | [] => 1
  | k :: ks => rvsz k + rvszL ks + 1
end

theorem rvszL_eq : ∀ ks : List RT, rvszL ks = 1 + (ks.map (fun k => rvsz k + 1)).sum
  | [] => by simp [rvszL]
  | k :: ks => by simp [rvszL, rvszL_eq ks]; omega

theorem rvsz_le {β : ℕ} : ∀ t : RT, (∀ X ∈ t.bags, X.card ≤ β) → rvsz t + 1 ≤ t.size * (2 * β + 4) := by
  intro t
  induction t using RT.ind with
  | h X ks ih =>
    intro hb
    have hX : X.card ≤ β := hb X (by simp [RT.bags])
    have hk : ∀ k ∈ ks, rvsz k + 1 ≤ k.size * (2 * β + 4) := by
      intro k hk
      refine ih k hk (fun Y hY => hb Y ?_)
      have : ∃ (pre : List (Finset ℕ)), True := ⟨[], trivial⟩
      simp only [RT.bags, List.mem_cons]
      right
      have hall : ∀ ks' : List RT, k ∈ ks' → ∀ Y ∈ k.bags, Y ∈ RT.bagsL ks' := by
        intro ks'
        induction ks' with
        | nil => intro h; simp at h
        | cons a l ihl =>
          intro h Y hY
          simp only [RT.bagsL, List.mem_append]
          rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl hY
          · exact Or.inr (ihl h Y hY)
      exact hall ks hk Y hY
    have hsum : ((ks.map (fun k => rvsz k + 1)).sum) ≤ (ks.map (fun k => k.size * (2 * β + 4))).sum := by
      apply List.sum_le_sum
      intro k0 hk0
      have := hk k0 hk0
      omega
    have hsz : (ks.map (fun k => k.size * (2 * β + 4))).sum = (ks.map RT.size).sum * (2 * β + 4) :=
      List.sum_map_mul_right ..
    have hv : rvsz (RT.node X ks) = 2 * X.card + 2 + rvszL ks := by simp [rvsz]; omega
    rw [hv, rvszL_eq, size_node']
    nlinarith

/-- The cell size of the tree returned by `extract`. -/
theorem extract_vsz_le {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {nt : NT} (hg : nt.Good adj)
    (hW : nt.under ⊆ W) (hw : nt.toRT.Width (k + 1)) : ∀ c ∈ tables adj k nt, ∀ t, extract adj k nt c = some t →
      rvsz t ≤ (2 * k + 8) * (2 * k + 6) * nt.size := by
  intro c hc t ht
  have hsz := extract_size_aux hs hg hW hw c hc t ht
  obtain ⟨-, hsp⟩ := extract_all hs hg hW c hc
  obtain ⟨hp, -⟩ := hsp t ht
  have hb : ∀ X ∈ t.bags, X.card ≤ k + 1 := hp.2
  have := rvsz_le (β := k + 1) t hb
  calc rvsz t ≤ t.size * (2 * (k + 1) + 4) := by omega
    _ ≤ ((2 * k + 8) * nt.size) * (2 * (k + 1) + 4) := Nat.mul_le_mul_right _ hsz
    _ = (2 * k + 8) * (2 * k + 6) * nt.size := by ring

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Size.Statements` -/

end SourceModule66

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

theorem sz_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (CT.node S y ks) = sz S + (sz y + sz ks + 1) + 1 := by
  simp only [sz, toVal_ct, Val.size]

theorem sz_ctl_of (ks : List CT) (h : ∀ k ∈ ks, sz k = k.vsz) : sz ks = CT.vszL ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [sz_cons, h k (by simp), ih (fun k hk => h k (by simp [hk]))]
    simp [CT.vszL]

/-- **`sz` of a characteristic is P1's cell count `CT.vsz`.** -/
theorem sz_ct_eq (c : CT) : sz c = c.vsz := by
  induction c using CT.ind with
  | h S y ks ih =>
    rw [sz_ct_node, sz_finset, sz_list_nat, sz_ctl_of ks ih]
    simp only [CT.vsz]

theorem count_le_sz (c : CT) : c.count ≤ sz c := by
  have hL : ∀ ks : List CT, (∀ k ∈ ks, k.count ≤ sz k) → CT.countL ks ≤ sz ks := by
    intro ks
    induction ks with
    | nil => intro _; simp [CT.countL]
    | cons k ks ih =>
      intro h
      have := h k (by simp)
      have := ih (fun k hk => h k (by simp [hk]))
      rw [sz_cons]; simp only [CT.countL]; omega
  induction c using CT.ind with
  | h S y ks ih =>
    have := hL ks ih
    rw [sz_ct_node]; simp only [CT.count]
    have := sz_pos S; have := sz_pos y
    omega

/-- Cell form of `tables_vsz_le`: every entry of every table has at most `128 (k+2)^3` cells. -/
theorem tables_sz_le {adj : Adj} {k : ℕ} {nt : NT} (hg : nt.Good adj) (hw : nt.toRT.Width (k + 1)) :
    ∀ c ∈ tables adj k nt, sz c ≤ 128 * (k + 2) ^ 3 := by
  intro c hc; rw [sz_ct_eq]; exact CT.tables_vsz_le hg hw c hc

/-! ## `RT` -/

theorem sz_rt_node (X : Finset ℕ) (ks : List RT) : sz (RT.node X ks) = sz X + sz ks + 1 := by
  simp only [sz, toVal_rt, Val.size]

theorem sz_rtl_of (ks : List RT) (h : ∀ k ∈ ks, sz k = rvsz k) : sz ks = rvszL ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [sz_cons, h k (by simp), ih (fun k hk => h k (by simp [hk]))]
    simp [rvszL]

/-- **`sz` of a real tree is P1's cell count `rvsz`.** -/
theorem sz_rt_eq (t : RT) : sz t = rvsz t := by
  induction t using RT.ind with
  | h X ks ih =>
    rw [sz_rt_node, sz_finset, sz_rtl_of ks ih]
    simp only [rvsz]

/-- Cell form of `extract_vsz_le`. -/
theorem extract_sz_le {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {nt : NT} (hg : nt.Good adj)
    (hW : nt.under ⊆ W) (hw : nt.toRT.Width (k + 1)) : ∀ c ∈ tables adj k nt, ∀ t, extract adj k nt c = some t →
      sz t ≤ (2 * k + 8) * (2 * k + 6) * nt.size := by
  intro c hc t ht; rw [sz_rt_eq]; exact extract_vsz_le hs hg hW hw c hc t ht

/-! ## `NT` -/

/-- Number of non-leaf nodes. -/
def _root_.Lax689794Proofs.Trees.NT.inner : NT → ℕ
  | .leaf => 0
  | .intro _ c => c.inner + 1
  | .forget _ c => c.inner + 1
  | .join a b => a.inner + b.inner + 1

theorem sz_nt_leaf : sz NT.leaf = 1 := by rfl

theorem sz_nt_intro (v : ℕ) (c : NT) : sz (NT.intro v c) = sz c + 4 := by
  simp only [sz, toVal_nt_intro, Val.size]; omega

theorem sz_nt_forget (v : ℕ) (c : NT) : sz (NT.forget v c) = sz c + 4 := by
  simp only [sz, toVal_nt_forget, Val.size]; omega

theorem sz_nt_join (a b : NT) : sz (NT.join a b) = sz a + sz b + 3 := by
  simp only [sz, toVal_nt_join, Val.size]; omega

/-- **Exact cell count of a nice tree.** -/
theorem sz_nt_eq : ∀ nt : NT, sz nt = 4 * nt.inner + 1
  | .leaf => rfl
  | .intro v c => by rw [sz_nt_intro, sz_nt_eq c]; simp only [NT.inner]; omega
  | .forget v c => by rw [sz_nt_forget, sz_nt_eq c]; simp only [NT.inner]; omega
  | .join a b => by rw [sz_nt_join, sz_nt_eq a, sz_nt_eq b]; simp only [NT.inner]; omega

theorem inner_lt_size : ∀ nt : NT, nt.inner + 1 ≤ nt.size ∧ nt.size ≤ 2 * nt.inner + 1
  | .leaf => by simp [NT.inner, NT.size]
  | .intro v c => by have := inner_lt_size c; simp only [NT.inner, NT.size]; omega
  | .forget v c => by have := inner_lt_size c; simp only [NT.inner, NT.size]; omega
  | .join a b => by have := inner_lt_size a; have := inner_lt_size b; simp only [NT.inner, NT.size]; omega

/-- `2 · size nt ≤ sz nt + 1`. -/
theorem size_le_sz_nt (nt : NT) : 2 * nt.size ≤ sz nt + 1 := by
  have := inner_lt_size nt; rw [sz_nt_eq]; omega

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

theorem mx_foldr_max_le {y : List ℕ} {M : ℕ} : y.foldr max 0 ≤ M ↔ ∀ a ∈ y, a ≤ M := by
  induction y with
  | nil => simp
  | cons a y ih => simp [ih]

theorem maxEntryL_le {M : ℕ} : ∀ ks : List CT, CT.maxEntryL ks ≤ M ↔ ∀ k ∈ ks, k.maxEntry ≤ M
  | [] => by simp [CT.maxEntryL]
  | k :: ks => by simp [CT.maxEntryL, maxEntryL_le ks]

theorem mx_ct_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    mx (CT.node S y ks) = max (mx S) (max (mx y) (mx ks)) := by
  simp only [mx, toVal_ct, Val.maxNat]

/-- **`mx` of a characteristic**: all its vertices and all its sequence entries are `≤ M`. -/
theorem mx_ct_le_iff (c : CT) {M : ℕ} : mx c ≤ M ↔ (∀ v ∈ c.verts, v ≤ M) ∧ c.maxEntry ≤ M := by
  induction c using CT.ind with
  | h S y ks ih =>
    rw [mx_ct_node, max_le_iff, max_le_iff, mx_finset_le, mx_list_le, mx_list_le]
    simp only [CT.maxEntry, max_le_iff, mx_foldr_max_le, maxEntryL_le, CT.mem_verts_node]
    simp only [mx_nat]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun v hv => ?_, h2, fun k hk => ((ih k hk).1 (h3 k hk)).2⟩
      rcases hv with hv | ⟨k, hk, hv⟩
      · exact h1 v hv
      · exact ((ih k hk).1 (h3 k hk)).1 v hv
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun v hv => h1 v (Or.inl hv), h2, fun k hk => (ih k hk).2 ⟨fun v hv => h1 v (Or.inr ⟨k, hk, hv⟩), h3 k hk⟩⟩

/-- Natural numbers inside a well-formed characteristic over `B` with entries `≤ kmax`. -/
theorem mx_ct_le_of_wf {B : Finset ℕ} {kmax : ℕ} {t : CT} (h : t.Wf B kmax) {M : ℕ}
    (hB : ∀ v ∈ B, v ≤ M) (hk : kmax ≤ M) : mx t ≤ M :=
  (mx_ct_le_iff t).2 ⟨fun v hv => hB v (h.verts_eq ▸ hv), le_trans h.bounded hk⟩

/-- The vertices named by `intro`/`forget` constructors of a nice tree. -/
def _root_.Lax689794Proofs.Trees.NT.mentioned : NT → Finset ℕ
  | .leaf => ∅
  | .intro v c => insert v c.mentioned
  | .forget v c => insert v c.mentioned
  | .join a b => a.mentioned ∪ b.mentioned

theorem le_mx_nt : ∀ (nt : NT) {v : ℕ}, v ∈ nt.mentioned → v ≤ mx nt
  | .leaf, v, h => by simp [NT.mentioned] at h
  | .intro w c, v, h => by
    simp only [NT.mentioned, Finset.mem_insert] at h
    simp only [mx, toVal_nt_intro, Val.maxNat]
    rcases h with rfl | h
    · omega
    · have := le_mx_nt c h; simp only [mx] at this; omega
  | .forget w c, v, h => by
    simp only [NT.mentioned, Finset.mem_insert] at h
    simp only [mx, toVal_nt_forget, Val.maxNat]
    rcases h with rfl | h
    · omega
    · have := le_mx_nt c h; simp only [mx] at this; omega
  | .join a b, v, h => by
    simp only [NT.mentioned, Finset.mem_union] at h
    simp only [mx, toVal_nt_join, Val.maxNat]
    rcases h with h | h
    · have := le_mx_nt a h; simp only [mx] at this; omega
    · have := le_mx_nt b h; simp only [mx] at this; omega

end Lax689794Proofs.Fun

end SourceModule67

-- Lax689794Proofs.Fun.E2
section SourceModule68

/-! ### `Lax689794Proofs.Fun.E2Defs` -/

section

/-!
# E2: the table `e2Tbl` (ids `160 … 255`) — `norm`, `forgetC`, `joinC`, `domCB` as F-functions

Ids:

| id | function | arguments |
|---|---|---|
| 160 `fVerts` | `CT.verts` | `[c]` |
| 161 `fVertsL` | `CT.vertsL` | `[ks]` |
| 162 `fKeyLe` | `decide (key S a ≤ key S b)` | `[S, a, b]` |
| 163 `fSortKids` | `CT.sortKids` | `[S, ks]` |
| 164 `fKeep` | `CT.keep` | `[S, k]` |
| 165 `fNormNode` | `CT.normF`-shaped `normNode` on the *filtered/normalised* kids | `[S, y, ks]` |
| 166 `fNorm` | `CT.norm` | `[c]` |
| 167 `fNormC` | `norm` with a dummy context (calling convention of `map`) | `[ctx, c]` |
| 168 `fRelE` | `CT.relabel (·.erase x)` (also usable as a `map` callee) | `[x, c]` |
| 169 `fForgetC` | `CT.forgetC` | `[x, c]` |
| 170 `fSubC` | `e - c` (`map` callee) | `[c, e]` |
| 171 `fSubMap` | `d.map (· - c)` (`map` callee) | `[c, d]` |
| 172 `fLeK` | `decide (e ≤ kmax)` | `[kmax, e]` |
| 173 `fAllLe` | `d.all (· ≤ kmax)` | `[kmax, d]` |
| 174 `fJoinYs` | the list `ys` of `joinC` | `[S, kmax, y, y']` |
| 175 `fMkNode` | `node S d kk` (`map` callee, context `(S, kk)`) | `[(S, kk), d]` |
| 176 `fMapKK` | `ys.map (node S · kk)` (`flatMap` callee, context `(S, ys)`) | `[(S, ys), kk]` |
| 177 `fJoinC` | `CT.joinC` | `[kmax, a, b]` |
| 178 `fJoinKids` | `CT.joinKids` | `[kmax, ks, ks']` |
| 179 `fConsTo` | `c :: l` | `[c, l]` |
| 180 `fConsAll` | `rest.map (c :: ·)` (`flatMap` callee, context `rest`) | `[rest, c]` |
| 181 `fDomC` | `CT.domCB` | `[a, b]` |
| 182 `fDomCL` | `CT.domCBL` | `[ks, ks']` |

The function `ringTypList` (E1) is called through an id `rid` that the assembler chooses (`e2Tbl rid`).
-/

namespace Lax689794Proofs.Fun

namespace E2

open Lib1

theorem ext_lib (rid : ℕ) : Lib.Δ ⊑ e2Δ rid := Ext.layer (e2Tbl rid) (fun _ _ h => Lib.Δ_lt h)

theorem Δ_relE (rid : ℕ) : e2Δ rid fRelE = some relETm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fRelE by decide)]; rfl

theorem Δ_forgetC (rid : ℕ) : e2Δ rid fForgetC = some forgetCTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fForgetC by decide)]; rfl

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Base` -/

section

/-!
# arithmetic of tree recursions, size lemmas, `verts`, `keyLe`, `sortKids`

* `wt c = 2·count c - 1`; `tree_step` : the potential argument that turns a per-node cost `C·(m+1)·s^e`
  (`m` = number of kids) into the whole-tree bound `C·wt c·s^e ≤ 2C·count·s^e`;
* `card_verts_le : |verts c| ≤ sz c`, `sz_relE_le`, `sz_norm_le`;
* `verts_runs`, `keyLe_runs`, `sortKids_runs`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1

/-! ## potentials -/

def wt (c : CT) : ℕ := 2 * c.count - 1

theorem count_ge_one (c : CT) : 1 ≤ c.count := by cases c; simp only [count]; omega

theorem wt_node (S : Finset ℕ) (y : List ℕ) (ks : List CT) : wt (node S y ks) = 2 * countL ks + 1 := by
  simp [wt, count]; omega

theorem sum_wt : ∀ ks : List CT, (ks.map wt).sum + ks.length = 2 * countL ks
  | [] => by simp [countL]
  | k :: ks => by
    have h := sum_wt ks
    have h1 := count_ge_one k
    simp only [List.map_cons, List.sum_cons, List.length_cons, countL, wt]
    omega

theorem sum_le_aux {α : Type} (l : List α) (u : α → ℕ) (C e sc : ℕ) (wf : α → ℕ)
    (h : ∀ a ∈ l, u a ≤ sc) :
    (l.map (fun a => C * wf a * (u a) ^ e)).sum ≤ C * sc ^ e * (l.map wf).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 : u a ^ e ≤ sc ^ e := Nat.pow_le_pow_left (h a (List.mem_cons_self ..)) e
    simp only [List.map_cons, List.sum_cons]
    have h3 : C * wf a * u a ^ e ≤ C * sc ^ e * wf a := by
      calc C * wf a * u a ^ e = C * (wf a) * u a ^ e := rfl
        _ ≤ C * wf a * sc ^ e := Nat.mul_le_mul_left _ h2
        _ = C * sc ^ e * wf a := by ring
    nlinarith

/-- The potential argument: kids' bounds `C·wt k·(u k)^e` plus the local `C·(m+1)·sc^e` fit in `C·wt c·sc^e`. -/
theorem tree_step (ks : List CT) (u : CT → ℕ) (C e sc : ℕ) (h : ∀ k ∈ ks, u k ≤ sc) :
    (ks.map (fun k => C * wt k * (u k) ^ e)).sum + C * (ks.length + 1) * sc ^ e ≤
      C * (2 * countL ks + 1) * sc ^ e := by
  have h1 := sum_le_aux ks u C e sc wt h
  have h2 := sum_wt ks
  have h3 : C * sc ^ e * (ks.map wt).sum + C * (ks.length + 1) * sc ^ e = C * (2 * countL ks + 1) * sc ^ e := by
    rw [← h2]; ring
  omega

/-! ## sizes -/

theorem sz_finset_card (S : Finset ℕ) : S.card ≤ sz S := by rw [sz_finset]; omega

theorem sz_ct_node' (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    sz (node S y ks) = sz S + sz y + sz ks + 2 := by rw [sz_ct_node]; omega

theorem sz_le_of_mem_kids {k : CT} {S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : k ∈ ks) :
    sz k < sz (node S y ks) := by
  have := sz_le_of_mem h
  rw [sz_ct_node']
  have := sz_pos S; have := sz_pos y
  omega

theorem sz_S_le (S : Finset ℕ) (y : List ℕ) (ks : List CT) : sz S < sz (node S y ks) := by
  rw [sz_ct_node']; have := sz_pos y; have := sz_pos ks; omega

theorem sz_ks_le (S : Finset ℕ) (y : List ℕ) (ks : List CT) : sz ks < sz (node S y ks) := by
  rw [sz_ct_node']; have := sz_pos S; have := sz_pos y; omega

/-! ## `Ext` plumbing -/

section ext

variable {rid : ℕ} {Δ' : ℕ → Option Tm}

theorem ext1 (hΔ : e2Δ rid ⊑ Δ') : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans (ext_lib rid) hΔ)

theorem ext3 (hΔ : e2Δ rid ⊑ Δ') : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 (Ext.trans (ext_lib rid) hΔ)

end ext

/-! ## `verts` -/

/-! ## `keyLe`, `sortKids` -/

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Sz` -/

section

/-!
# sizes never grow under `norm`, `relabel (erase ·)`, `filter`, `sort`, `typical`

`sz_norm_le : sz (norm c) ≤ sz c` and the same for `forgetC`.  These make the cost of `norm` and `forgetC` bounds in terms of
the *input* size only.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lax689794Proofs.Seq

theorem sz_filter_le {α : Type} [ToVal α] (p : α → Bool) : ∀ l : List α, sz (l.filter p) ≤ sz l
  | [] => by simp
  | a :: l => by
    have ih := sz_filter_le p l
    rw [List.filter_cons]
    split_ifs
    · rw [sz_cons, sz_cons]; omega
    · rw [sz_cons]; omega

theorem sz_map_le {α β : Type} [ToVal α] [ToVal β] (f : α → β) : ∀ l : List α,
    (∀ a ∈ l, sz (f a) ≤ sz a) → sz (l.map f) ≤ sz l
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have ih := sz_map_le f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons, sz_cons, sz_cons]; omega

theorem sz_perm {α : Type} [ToVal α] {l l' : List α} (h : l.Perm l') : sz l = sz l' := by
  rw [sz_list, sz_list, h.length_eq, (h.map sz).sum_eq]

theorem sz_take_le {α : Type} [ToVal α] (n : ℕ) : ∀ l : List α, sz (l.take n) ≤ sz l
  | [] => by simp
  | a :: l => by
    cases n with
    | zero => simp; have := sz_pos (a :: l); omega
    | succ n =>
      have ih := sz_take_le n l
      rw [List.take_succ_cons, sz_cons, sz_cons]; omega

theorem typical_length_le_length_aux (t : List ℕ) : ∀ (a : List ℕ),
    (a.foldl push t).length ≤ t.length + a.length
  | [] => by simp
  | y :: a => by
    have h := typical_length_le_length_aux (push t y) a
    have h2 : (push t y).length ≤ t.length + 1 := by
      simp only [push, List.length_append, List.length_singleton]
      have := E1A.length_cut_le t y; omega
    simp only [List.foldl_cons, List.length_cons]; omega

theorem typical_length_le_length (a : List ℕ) : (typical a).length ≤ a.length := by
  have := typical_length_le_length_aux [] a
  simpa [typical] using this

theorem sz_typical_le (a : List ℕ) : sz (typical a) ≤ sz a := by
  rw [sz_list_nat, sz_list_nat]
  have := typical_length_le_length a
  omega

theorem sz_mem_add_two {α : Type} [ToVal α] {a : α} {l : List α} (h : a ∈ l) : sz a + 2 ≤ sz l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [sz_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have := sz_pos l; omega
    · have := ih h; have := sz_pos b; omega

theorem sz_norm_le : ∀ c : CT, sz (norm c) ≤ sz c := by
  intro c
  induction c using CT.ind with
  | h S y ks ih =>
    have hmap : sz (ks.map norm) ≤ sz ks := sz_map_le norm ks ih
    rw [norm_node']
    have hFsz := sz_filter_le (keep S) (ks.map norm)
    have hFmem : ∀ k ∈ (ks.map norm).filter (keep S), sz k + 2 ≤ sz ks := by
      intro k hk
      have hk' := (List.mem_filter.1 hk).1
      obtain ⟨k', hk'', rfl⟩ := List.mem_map.1 hk'
      have := sz_mem_add_two hk''
      have := ih k' hk''
      omega
    generalize (ks.map norm).filter (keep S) = F at hFsz hFmem
    have hy := sz_take_le 1 y
    have hp1 := sz_pos ks
    rw [sz_ct_node' S y ks]
    cases F with
    | nil =>
      rw [normF_nil, sz_ct_node']
      have : sz ([] : List CT) = 1 := rfl
      omega
    | cons k F' =>
      cases F' with
      | nil =>
        have hk := hFmem k (by simp)
        rw [normF_single]
        split_ifs with hS
        · obtain ⟨kS, ky, kks⟩ := k
          simp only [CT.S, CT.y, CT.kids]
          rw [sz_ct_node']
          have h1 := sz_typical_le (y ++ ky)
          have h2 := sz_append y ky
          rw [sz_ct_node'] at hk
          omega
        · rw [sz_ct_node']
          have : sz [k] = sz k + 2 := by rw [sz_cons]; rfl
          omega
      | cons k2 F'' =>
        rw [normF_ge2, sz_ct_node', sz_perm (sortKids_perm S _)]
        omega

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Norm` -/

/-!
# `keep`, `normNode`, `norm` as F-functions

* `keep_runs`, `normNode_runs` (cost `3000 (m+1) (s+1)^4`, `m` = number of kids);
* `norm_runs_aux` : `Runs fNorm [toVal c] (toVal (norm c)) (3100 · wt c · (sz c + 1)^4)`, `wt c = 2 count c - 1`
  (the per-node local cost is charged through the potential `tree_step` of `E2Base`);
* `norm_runs` : cost `6200 (s + 1)^5` for `sz c ≤ s`, hypothesis `14000 (s+1)^5 < B`.
-/

/-! ### `Lax689794Proofs.Fun.E2Forget` -/

section

/-!
# `forgetC` as an F-function

`relE x c = relabel (·.erase x) c` (id 168, also the `map` callee of its own recursion) and `forgetC x c = norm (relE x c)`.
Cost `≤ 7000 (s + 1)^5` for `sz c ≤ s`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

theorem sz_erase_le (x : ℕ) (S : Finset ℕ) : sz (S.erase x) ≤ sz S := by
  rw [sz_finset, sz_finset]; have := Finset.card_erase_le (a := x) (s := S); omega

theorem sz_relabel_le (x : ℕ) : ∀ c : CT, sz (relabel (fun S => S.erase x) c) ≤ sz c := by
  intro c
  induction c using CT.ind with
  | h S y ks ih =>
    rw [relabel_node, sz_ct_node', sz_ct_node']
    have := sz_map_le (relabel (fun S => S.erase x)) ks ih
    have := sz_erase_le x S
    omega

section forget

variable {rid : ℕ} {Δ' : ℕ → Option Tm} (hΔ : e2Δ rid ⊑ Δ') (hE : E1A.Δ ⊑ Δ') (B : ℕ)

include hΔ

omit hE in
theorem relE_runs_aux (x : ℕ) (c : CT) (hB : 300 * (2 * count c) * (sz c + 1) + 300 < B) :
    Runs Δ' B fRelE [toVal x, toVal c] (toVal (relabel (fun S => S.erase x) c)) (100 * wt c * (sz c + 1)) := by
  induction c using CT.ind with
  | h S y ks ih =>
    have hwt := wt_node S y ks
    have hcnode : count (node S y ks) = 1 + countL ks := rfl
    have hsz := sz_ks_le S y ks
    have hSz := sz_S_le S y ks
    have hcS := sz_finset_card S
    have hm : ks.length ≤ sz ks := length_le_sz ks
    have hcpos := count_ge_one (node S y ks)
    have hlit : fRelE < B := by
      show 168 < B
      have := Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 300) (by omega : 0 < 2 * count (node S y ks))) (by omega : 0 < sz (node S y ks) + 1)
      omega
    have hk : ∀ k ∈ ks, Runs Δ' B fRelE [toVal x, toVal k] (toVal (relabel (fun S => S.erase x) k))
        (100 * wt k * (sz k + 1)) := by
      intro k hk
      refine ih k hk ?_
      have h6 : count k ≤ count (node S y ks) := by
        have := count_le_countL_of_mem hk; rw [hcnode]; omega
      have h7 := sz_le_of_mem_kids (S := S) (y := y) hk
      have h9 : 300 * (2 * count k) * (sz k + 1) ≤ 300 * (2 * count (node S y ks)) * (sz (node S y ks) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h6)) (by omega)
      omega
    have hmap := Lib1.map_runs (ext1 hΔ) B fRelE (toVal x) (relabel (fun S => S.erase x))
      (fun k => 100 * wt k * (sz k + 1)) ks hk
    have herase := Lib3.erase_runs (ext3 hΔ) B x S
    have hts := tree_step ks (fun k => sz k + 1) 100 1 (sz (node S y ks) + 1)
      (fun k hk => by have := sz_le_of_mem_kids (S := S) (y := y) hk; omega)
    simp only [pow_one] at hts
    rw [relabel_node]
    refine Runs.mk (hΔ _ _ (Δ_relE rid)) ?_
    simp only [toVal_ct]
    apply EvLe.mono
    · (apply EvLe.cons; apply Runs.evle ?hargs40648_1 ?hrun40648_1; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => assumption); apply EvLe.cons; apply EvLe.fst; apply EvLe.snd;
       apply EvLe.var; (on_goal 4 => apply Runs.evle ?hargs40648_15 ?hrun40648_15);
       (on_goal 7 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
       (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
       (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.snd);
       (on_goal 8 => apply EvLe.snd); (on_goal 8 => apply EvLe.var);
       (on_goal 11 => exact EvLL.nil); (on_goal 5 => omega); (on_goal 5 => rfl);
       (on_goal 5 => rfl); (on_goal 5 => rfl); (on_goal 5 => assumption); rfl)
    · rw [hwt]
      nlinarith

theorem relE_runs (x : ℕ) (c : CT) (s : ℕ) (hc : sz c ≤ s) (hB : 1300 * (s + 1) ^ 2 < B) :
    Runs Δ' B fRelE [toVal x, toVal c] (toVal (relabel (fun S => S.erase x) c)) (200 * (s + 1) ^ 2) := by
  have h1 := count_le_sz c
  have h2 : wt c ≤ 2 * count c := by unfold wt; omega
  have h3 : count c * (sz c + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (s + 1) * (s + 1) = (s + 1) ^ 2 := by ring
  refine (relE_runs_aux hΔ B x c ?_).mono ?_
  · nlinarith
  · nlinarith [Nat.zero_le (wt c)]

include hE in
theorem forgetC_runs (x : ℕ) (c : CT) (s : ℕ) (hc : sz c ≤ s) (hB : 14000 * (s + 1) ^ 5 + 100 < B) :
    Runs Δ' B fForgetC [toVal x, toVal c] (toVal (forgetC x c)) (7000 * (s + 1) ^ 5) := by
  have hsq : (s + 1) ^ 2 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hone : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hr := relE_runs hΔ B x c s hc (by omega)
  have hn := norm_runs hΔ hE B (relabel (fun S => S.erase x) c) s
    (le_trans (sz_relabel_le x c) hc) (by omega)
  refine Runs.mk (hΔ _ _ (Δ_forgetC rid)) ?_
  unfold forgetC
  apply EvLe.mono
  · (apply Runs.evle ?hargs41833_0 ?hrun41833_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs41833_2 ?hrun41833_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · omega

end forget

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Join1` -/

/-!
# `joinC`, part 1 — Lean-level facts and the helpers (`subMap`, `allLe`, `joinYs`, `mapKK`, `consAll`)

Notation: `xb nb k = cbound nb k 1 = 2^(4(nb+k+2))` (so `cbound nb k m = (xb nb k)^m`);  `4^(2k+1) ≤ xb`, `k+1 ≤ xb`, `256 ≤ xb`.
-/

/-! ## Lean-level facts -/

/-! ## `Runs` helpers -/

/-! ### `Lax689794Proofs.Fun.E2Join2` -/

/-!
# `joinC` and `joinKids` as F-functions

Cost of `joinC kmax a b` for `Good B0 a`, `Good B0 b`, entries `≤ kmax`, `sz ≤ s`:

    Hb X R0 s a = 8000 (s+1) (X^3)^(count a) + count a · R0,     X = cbound |B0| kmax 1 = 2^(4(|B0|+kmax+2)),

where `R0` bounds the cost of one call of `ringTypList` on entries `≤ kmax` and length `≤ 2 kmax + 1`.
-/

/-! ### `Lax689794Proofs.Fun.E2Dom` -/

/-!
# `domCB` as an F-function (used by `realIntro` / `realJoin`)

`domCB a b` (`DomC`-decision).  Cost `C · wt a` with `C = 60·3^(2L) + 60 s + 300` when every run sequence of `a`, `b` has length `≤ L`
(`CT.RB s L`) and `sz ≤ s`; the exponential factor is `E1A.domB`'s (`60·3^(|y|+|y'|)`, as the Lean recursion).
-/

/-! ### `Lax689794Proofs.Fun.E2` -/

section

/-!
# E2: the assembled interface — table `e2Tbl` (ids 160…182), concrete cost bounds with the E1 functions

`e2Tbl rid` (E2Defs) has the E2 functions; `rid` is the id of `ringTypList` in the assembled table.  With E1's table
(`E1.e1Tbl`, ids `128 … 157`, `ringTypList` at `E1C.fRingTypList = 152`) the combined table is `e12Tbl`.

**How the assembler uses this.**  Every theorem below is stated for an arbitrary table `Δ'` with `hΔ : e2Δ 152 ⊑ Δ'` and
`hE1 : E1.e1Δ ⊑ Δ'` (for the assembly `layerΔ Lib.Δ 128 (orElseΔ e1Tbl (orElseΔ (e2Tbl 152) e3Tbl))`, obtain both by
`Ext.layer_mono (Ext.orElse_left …)` / `Ext.layer_mono (Ext.orElse_right (disj) …)`; `e2Tbl_disj_e1` is the disjointness fact).
The ids are `E2.fNorm = 166`, `E2.fForgetC = 169`, `E2.fJoinC = 177`, `E2.fJoinKids = 178`, `E2.fDomC = 181`, `E2.fKeyLe`, `E2.fSortKids`, `E2.fVerts`.

| Lean function | id | arguments | theorem | cost |
|---|---|---|---|---|
| `CT.norm` | `fNorm` | `[c]` | `norm_runs_e12` | `6200 (s+1)^5`, `sz c ≤ s` |
| `CT.forgetC` | `fForgetC` | `[x, c]` | `forgetC_runs_e12` | `7000 (s+1)^5` |
| `CT.joinC` | `fJoinC` | `[kmax, a, b]` | `joinC_runs_e12` | `14000 (s+1) 2^(48 (|B|+kmax+2)^3)` for `Wf B kmax a, b`, `sz ≤ s` |
| `CT.domCB` | `fDomC` | `[a, b]` | `domC_runs_e12` | `(30 s + 60·3^(2L) + 100)·2 count a`, run sequences `≤ L` |
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

/-! ## the interface with `ringTypList` -/

/-! ## the pure-arithmetic bound on the `ringTypList` contribution -/

theorem sq_le_pow2 (m : ℕ) : (m + 1) ^ 2 ≤ 2 ^ (2 * m) := by
  have h : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  calc (m + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]

theorem f_lin (m : ℕ) : (2 * m + 2) ^ 2 ≤ 2 ^ (2 * m + 2) := by
  calc (2 * m + 2) ^ 2 = 4 * (m + 1) ^ 2 := by ring
    _ ≤ 4 * 2 ^ (2 * m) := Nat.mul_le_mul_left _ (sq_le_pow2 m)
    _ = 2 ^ (2 * m + 2) := by rw [pow_add]; ring

theorem f_four (k : ℕ) : (4 ^ (2 * k + 1) + 1) ^ 2 ≤ 2 ^ (8 * k + 6) := by
  have e : 4 ^ (2 * k + 1) = 2 ^ (4 * k + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have h1 : 4 ^ (2 * k + 1) + 1 ≤ 2 ^ (4 * k + 3) := by
    have hA : 1 ≤ 4 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
    calc 4 ^ (2 * k + 1) + 1 ≤ 2 * 4 ^ (2 * k + 1) := by linarith
      _ = 2 ^ (4 * k + 3) := by rw [e, ← pow_succ']
  calc (4 ^ (2 * k + 1) + 1) ^ 2 ≤ (2 ^ (4 * k + 3)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (8 * k + 6) := by rw [← pow_mul]; congr 1; ring

theorem f_lin2 (k : ℕ) : (4 * k + 3) ^ 2 ≤ 2 ^ (2 * k + 4) := by
  have h1 : 4 * k + 3 ≤ 4 * 2 ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  calc (4 * k + 3) ^ 2 ≤ (4 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (2 * k + 4) := by
      rw [mul_pow, ← pow_mul, show (4 : ℕ) ^ 2 = 2 ^ 4 by norm_num, ← pow_add]; congr 1; ring

theorem arr4 (A X1 X2 X3 : ℕ) : A * (6000 * X1 * X2 * X3) = 6000 * (A * X1 * X2 * X3) := by ring

theorem join_R0_bound (nb k : ℕ) : (2 * nb + 2) ^ 2 * R0k k ≤ 6000 * 2 ^ (48 * (nb + k + 2) ^ 3) := by
  have f1 := f_lin nb
  have f2 := f_lin k
  have f3 := f_four k
  have f4 := f_lin2 k
  unfold R0k
  rw [arr4]
  have h5 : (2 * nb + 2) ^ 2 * (2 * k + 2) ^ 2 * (4 ^ (2 * k + 1) + 1) ^ 2 * (4 * k + 3) ^ 2 ≤
      2 ^ (2 * nb + 2) * 2 ^ (2 * k + 2) * 2 ^ (8 * k + 6) * 2 ^ (2 * k + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3) f4
  have h6 : 2 ^ (2 * nb + 2) * 2 ^ (2 * k + 2) * 2 ^ (8 * k + 6) * 2 ^ (2 * k + 4) = 2 ^ (2 * nb + 12 * k + 14) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have h7 : 2 * nb + 12 * k + 14 ≤ 48 * (nb + k + 2) ^ 3 := by
    have : nb + k + 2 ≤ (nb + k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h8 : 2 ^ (2 * nb + 12 * k + 14) ≤ 2 ^ (48 * (nb + k + 2) ^ 3) := Nat.pow_le_pow_right (by norm_num) h7
  have h9 := le_trans (le_trans h5 (le_of_eq h6)) h8
  exact Nat.mul_le_mul_left 6000 h9

theorem join_fit_arith (s E R : ℕ) (hE : 1 ≤ E) (hR : R ≤ 6000 * E) :
    28000 * (s + 1) * E + 2000 * (s + 1) + 2000 + R + 1000 ≤ (14000 * (s + 1) * E + 2) ^ 2 := by
  have h1 : 1 ≤ (s + 1) * E := Nat.mul_pos (by omega) hE
  nlinarith [Nat.zero_le ((s + 1) * E), Nat.zero_le (s + 1)]

/-! ## the concrete statements -/

section concrete

variable {Δ' : ℕ → Option Tm} (hΔ : e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') (B : ℕ)

include hΔ hE1

theorem forgetC_runs_e12 (x : ℕ) (c : CT) (s : ℕ) (hc : sz c ≤ s) (hB : 14000 * (s + 1) ^ 5 + 100 < B) :
    Runs Δ' B fForgetC [toVal x, toVal c] (toVal (forgetC x c)) (7000 * (s + 1) ^ 5) :=
  forgetC_runs hΔ (Ext.trans E1.extA hE1) B x c s hc hB

/-! ### the `Fits` forms: the hypothesis on `B` is `(cost + 2)^2 < B` (what `Fits B v cost` provides) -/

theorem forgetC_runs_fits (x : ℕ) (c : CT) (s : ℕ) (hc : sz c ≤ s) (hfit : (7000 * (s + 1) ^ 5 + 2) ^ 2 < B) :
    Runs Δ' B fForgetC [toVal x, toVal c] (toVal (forgetC x c)) (7000 * (s + 1) ^ 5) := by
  have h1 : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine forgetC_runs_e12 hΔ hE1 B x c s hc (lt_of_le_of_lt ?_ hfit)
  nlinarith

theorem joinC_runs_fits {B0 : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : a.Wf B0 kmax) (hb : b.Wf B0 kmax) (s : ℕ)
    (hsa : sz a ≤ s) (hsb : sz b ≤ s)
    (hfit : (14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) + 2) ^ 2 < B) :
    Runs Δ' B fJoinC [toVal kmax, toVal a, toVal b] (toVal (joinC kmax a b))
      (14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3)) := by
  have hR := join_R0_bound B0.card kmax
  have hR1 : R0k kmax ≤ 6000 * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) :=
    le_trans (Nat.le_mul_of_pos_left (R0k kmax) (Nat.pow_pos (by omega : 0 < 2 * B0.card + 2))) hR
  have hE : 1 ≤ 2 ^ (48 * (B0.card + kmax + 2) ^ 3) := Nat.one_le_two_pow
  exact joinC_runs_e12 hΔ hE1 B ha hb s hsa hsb (lt_of_le_of_lt (join_fit_arith s _ _ hE hR1) hfit)

end concrete

end E2

end Lax689794Proofs.Fun

end

end SourceModule68

-- Lax689794Proofs.Fun.E4Defs
section SourceModule71

/-!
# the table `e4Tbl` (ids `384 … 447`) — `nbrs`, `forgetTable`, `introTable`, `joinTable`, `tables`

`Adj` (a function) is not a value, so every function that reads adjacency takes the graph word `x : List ℕ` and reads
`adjOfWord x u v` (`= decide (u < n ∧ v < n ∧ x[1 + u n + v] = 1)`, `n = x[0]`, out of range `= 0`) with the library's `nth`.

| id | function | arguments |
|---|---|---|
| 384 `fAdjW` | `adjOfWord x u v` (a Boolean) | `[x, u, v]` |
| 385 `fNbrPred` | `w ↦ adjOfWord x v w` (`filter` callee, context `(x, v)`) | `[(x, v), w]` |
| 386 `fNbrs` | `nbrs (adjOfWord x) v B` | `[x, v, B]` |
| 387 `fNtBag` | `NT.bag nt` | `[nt]` |
| 388 `fForgetTable` | `forgetTable x T` | `[x, T]` |
| 389 `fIntroCb` | `t ↦ introC kmax v N t` (`flatMap` callee, context `(kmax, v, N)`) | `[(kmax, v, N), t]` |
| 390 `fIntroTable` | `introTable kmax v N T` | `[kmax, v, N, T]` |
| 391 `fJoinInner` | `cb ↦ joinC kmax ca cb` (context `(kmax, ca)`) | `[(kmax, ca), cb]` |
| 392 `fJoinOuter` | `ca ↦ Tb.flatMap (joinC kmax ca ·)` (context `(kmax, Tb)`) | `[(kmax, Tb), ca]` |
| 393 `fJoinTable` | `joinTable kmax Ta Tb` | `[kmax, Ta, Tb]` |
| 394 `fTables` | `tables (adjOfWord x) k nt` | `[x, k, nt]` |
| 395 `fTablesUn` | the same on the packed argument `(x, k, nt)` | `[p]` |
| 396 `fTablesFirst` | `(tables (adjOfWord x) k nt).head?` | `[x, k, nt]` |

`forgetTable`, `introTable`, `joinTable` are exactly the Lean definitions (`dedup` of a `map` / `flatMap`), so the
value of a run is *literally* the Lean function; only the cost needs the size bounds of P1.
-/

namespace Lax689794Proofs.Fun

namespace E4

open Lib1

theorem ext_lib : Lib.Δ ⊑ e4Δ := Ext.layer e4Tbl (fun _ _ h => Lib.Δ_lt h)

theorem Δ_adjW : e4Δ fAdjW = some adjWTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fAdjW by decide)]; rfl

theorem Δ_nbrPred : e4Δ fNbrPred = some nbrPredTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fNbrPred by decide)]; rfl

theorem Δ_nbrs : e4Δ fNbrs = some nbrsTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fNbrs by decide)]; rfl

theorem Δ_ntBag : e4Δ fNtBag = some ntBagTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fNtBag by decide)]; rfl

theorem Δ_forgetTable : e4Δ fForgetTable = some forgetTableTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fForgetTable by decide)]; rfl

theorem Δ_introTable : e4Δ fIntroTable = some introTableTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fIntroTable by decide)]; rfl

theorem Δ_joinInner : e4Δ fJoinInner = some joinInnerTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fJoinInner by decide)]; rfl

theorem Δ_joinOuter : e4Δ fJoinOuter = some joinOuterTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fJoinOuter by decide)]; rfl

theorem Δ_joinTable : e4Δ fJoinTable = some joinTableTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fJoinTable by decide)]; rfl

theorem Δ_tables : e4Δ fTables = some tablesTm := by
  simp [e4Δ, layerΔ_ge e4Tbl (show 128 ≤ fTables by decide)]; rfl

namespace Ext4

variable {Δ' : ℕ → Option Tm} (h : Ext4 Δ')

include h

theorem lib : Lib.Δ ⊑ Δ' := Ext.trans ext_lib h.e4

theorem l1 : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 h.lib

theorem l2 : Lib2.Δ ⊑ Δ' := Ext.trans Lib.ext2 h.lib

theorem l3 : Lib3.Δ ⊑ Δ' := Ext.trans Lib.ext3 h.lib

theorem l4 : Lib4.Δ ⊑ Δ' := Ext.trans Lib.ext4 h.lib

end Ext4

end E4

end Lax689794Proofs.Fun

end SourceModule71

-- Lax689794Proofs.Fun.E4Base
section SourceModule72

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees

section base

variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)

include hΔ

/-- `nth` with a default: out of range it is `0`. -/
theorem nth0_runs (xs : List ℕ) (i : ℕ) (hB : 1 < B) :
    Runs Δ' B fNth [toVal xs, toVal i] (toVal (xs.getD i 0)) (14 * xs.length + 9) := by
  induction xs generalizing i with
  | nil =>
    refine Runs.mk (hΔ.l1 _ _ Δ_nth) ?_
    simp only [List.getD_nil, toVal_nil]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    refine Runs.mk (hΔ.l1 _ _ Δ_nth) ?_
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         simp; apply EvLe.fst; apply EvLe.var; rfl)
      · simp
    | succ i =>
      have ih := ih i
      simp only [List.getD_cons_succ]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.eq; apply EvLe.var; (on_goal 2 => apply EvLe.lit); rfl; omega; rfl; rfl;
         rfl; apply Runs.evle ?hargs1034_15 ?hrun1034_15; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.sub);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.lit);
         (on_goal 10 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp; omega

/-- `adjOfWord x u v` read off the word (cost `≤ 28 |x| + 60`; needs `n² < B` only for the index arithmetic). -/
theorem adjW_runs (x : List ℕ) (u v : ℕ) (hB : 1 < B) (hn : (nOfWord x) ^ 2 < B) :
    Runs Δ' B fAdjW [toVal x, toVal u, toVal v] (toVal (adjOfWord x u v)) (28 * x.length + 60) := by
  have h0 : Runs Δ' B fNth [toVal x, toVal 0] (toVal (nOfWord x)) (14 * x.length + 9) :=
    nth0_runs hΔ B x 0 hB
  by_cases hu : u < nOfWord x
  · by_cases hv : v < nOfWord x
    · have h1 := nth0_runs hΔ B x (1 + u * nOfWord x + v) hB
      have hle : 1 + u * nOfWord x + v ≤ (nOfWord x) ^ 2 := by
        have h2 : u * nOfWord x + nOfWord x ≤ nOfWord x * nOfWord x := by nlinarith
        nlinarith
      have hlt : 1 + u * nOfWord x + v < B := lt_of_le_of_lt hle hn
      have e : toVal (adjOfWord x u v) = Val.nat (if x.getD (1 + u * nOfWord x + v) 0 = 1 then 1 else 0) := by
        simp [adjOfWord, hu, hv]
      rw [e]
      refine Runs.mk (hΔ.e4 _ _ Δ_adjW) ?_
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs2074_1 ?hrun2074_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
         apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
         simp [ * ]; apply EvLe.iteT; apply EvLe.lt; apply EvLe.var;
         (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.eq;
         apply Runs.evle ?hargs2074_28 ?hrun2074_28; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.add); (on_goal 4 => apply EvLe.add);
         (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLe.mul);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLe.var);
         (on_goal 16 => apply EvLe.var); (on_goal 21 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.lit; omega; rfl; rfl)
        all_goals first | omega | simp [hu, hv]
      · omega
    · have e : toVal (adjOfWord x u v) = Val.nat 0 := by simp [adjOfWord, hv]
      rw [e]
      refine Runs.mk (hΔ.e4 _ _ Δ_adjW) ?_
      apply EvLe.mono
      · (apply EvLe.letE; apply Runs.evle ?hargs2305_1 ?hrun2305_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
         apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl;
         simp [ * ]; apply EvLe.iteF; apply EvLe.lt; apply EvLe.var;
         (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ]; apply EvLe.lit; omega; rfl)
        all_goals first | omega | simp [hu, hv]
      · omega
  · have e : toVal (adjOfWord x u v) = Val.nat 0 := by simp [adjOfWord, hu]
    rw [e]
    refine Runs.mk (hΔ.e4 _ _ Δ_adjW) ?_
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs2526_1 ?hrun2526_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.lit); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
       apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl; simp [ * ];
       apply EvLe.lit; omega; rfl)
      all_goals first | omega | simp [hu]
    · omega

theorem nbrPred_runs (x : List ℕ) (v w : ℕ) (hB : 500 < B) (hn : (nOfWord x) ^ 2 < B) :
    Runs Δ' B fNbrPred [toVal (x, v), toVal w] (toVal (adjOfWord x v w)) (28 * x.length + 70) := by
  have h := adjW_runs hΔ B x v w (by omega) hn
  refine Runs.mk (hΔ.e4 _ _ Δ_nbrPred) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs2915_0 ?hrun2915_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

omit hΔ in
theorem toVal_nbrs (x : List ℕ) (v : ℕ) (Bg : Finset ℕ) :
    toVal (nbrs (adjOfWord x) v Bg) = toVal ((Bg.sort (· ≤ ·)).filter (fun w => adjOfWord x v w)) := by
  refine Lib3.toVal_finset_of_sorted ((Lib3.sorted_sort Bg).sublist List.filter_sublist) ?_
  intro a
  simp [nbrs, Finset.mem_filter, List.mem_filter, Finset.mem_sort]

theorem nbrs_runs (x : List ℕ) (v : ℕ) (Bg : Finset ℕ) (hB : 500 < B) (hn : (nOfWord x) ^ 2 < B) :
    Runs Δ' B fNbrs [toVal x, toVal v, toVal Bg] (toVal (nbrs (adjOfWord x) v Bg))
      (Bg.card * (28 * x.length + 120) + 60) := by
  have hf : ∀ w ∈ Bg.sort (· ≤ ·), Runs Δ' B fNbrPred [toVal (x, v), toVal w]
      (toVal (adjOfWord x v w)) (28 * x.length + 70) := fun w _ => nbrPred_runs hΔ B x v w hB hn
  have h := filter_runs hΔ.l1 B fNbrPred (toVal (x, v)) (fun w => adjOfWord x v w) (fun _ => 28 * x.length + 70)
    (Bg.sort (· ≤ ·)) hf
  have hsum : ((Bg.sort (· ≤ ·)).map (fun _ => 28 * x.length + 70)).sum = Bg.card * (28 * x.length + 70) := by
    simp
  rw [hsum, Finset.length_sort] at h
  rw [toVal_nbrs]
  have hl : toVal (Bg.sort (· ≤ ·)) = toVal Bg := rfl
  rw [hl] at h
  have hid : fNbrPred < B := by show 385 < B; omega
  refine Runs.mk (hΔ.e4 _ _ Δ_nbrs) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs4217_0 ?hrun4217_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var); (on_goal 9 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · nlinarith

/-! ### the bag of a nice tree -/

omit hΔ in
theorem bag_card_le_inner : ∀ nt : NT, nt.bag.card ≤ nt.inner
  | .leaf => by simp [NT.bag]
  | .intro v c => by
    have := bag_card_le_inner c
    have h2 := Finset.card_insert_le v c.bag
    simp only [NT.bag, NT.inner]; omega
  | .forget v c => by
    have := bag_card_le_inner c
    have h2 := Finset.card_erase_le (a := v) (s := c.bag)
    simp only [NT.bag, NT.inner]; omega
  | .join a b => by
    have := bag_card_le_inner a
    simp only [NT.bag, NT.inner]; omega

omit hΔ in
theorem bag_card_le_sz (nt : NT) : nt.bag.card ≤ sz nt := by
  have := bag_card_le_inner nt
  rw [sz_nt_eq]; omega

omit hΔ in
theorem bag_subset_mentioned : ∀ nt : NT, nt.bag ⊆ nt.mentioned
  | .leaf => by simp [NT.bag]
  | .intro v c => by
    have := bag_subset_mentioned c
    intro u hu
    simp only [NT.bag, Finset.mem_insert] at hu
    simp only [NT.mentioned, Finset.mem_insert]
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr (this h)
  | .forget v c => by
    have := bag_subset_mentioned c
    intro u hu
    simp only [NT.bag, Finset.mem_erase] at hu
    simp only [NT.mentioned, Finset.mem_insert]
    exact Or.inr (this hu.2)
  | .join a b => by
    have := bag_subset_mentioned a
    intro u hu
    simp only [NT.bag] at hu
    simp only [NT.mentioned, Finset.mem_union]
    exact Or.inl (this hu)

theorem ntBag_runs (hB : 500 < B) : ∀ nt : NT,
    Runs Δ' B fNtBag [toVal nt] (toVal nt.bag) (60 * sz nt ^ 2)
  | .leaf => by
    refine Runs.mk (hΔ.e4 _ _ Δ_ntBag) ?_
    simp only [toVal_nt_leaf, NT.bag, toVal_empty_finset, sz_nt_leaf]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  | .intro v c => by
    have ih := ntBag_runs hB c
    have h := Lib3.insert_runs hΔ.l3 B v c.bag
    have hc := bag_card_le_sz c
    have hp := sz_pos c
    have e : NT.bag (NT.intro v c) = insert v c.bag := rfl
    refine Runs.mk (hΔ.e4 _ _ Δ_ntBag) ?_
    rw [e]
    simp only [toVal_nt_intro, sz_nt_intro]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; simp; apply Runs.evle ?hargs6237_16 ?hrun6237_16;
       (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.fst);
       (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
       (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs6237_22 ?hrun6237_22);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · nlinarith
  | .forget v c => by
    have ih := ntBag_runs hB c
    have h := Lib3.erase_runs hΔ.l3 B v c.bag
    have hc := bag_card_le_sz c
    have hp := sz_pos c
    have e : NT.bag (NT.forget v c) = c.bag.erase v := rfl
    refine Runs.mk (hΔ.e4 _ _ Δ_ntBag) ?_
    rw [e]
    simp only [toVal_nt_forget, sz_nt_forget]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
       apply Runs.evle ?hargs6597_26 ?hrun6597_26; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply Runs.evle ?hargs6597_32 ?hrun6597_32);
       (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.snd);
       (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var);
       (on_goal 10 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => assumption);
       (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · nlinarith
  | .join a b => by
    have ih := ntBag_runs hB a
    have hp := sz_pos a
    have hq := sz_pos b
    have e : NT.bag (NT.join a b) = a.bag := rfl
    refine Runs.mk (hΔ.e4 _ _ Δ_ntBag) ?_
    rw [e]
    simp only [toVal_nt_join, sz_nt_join]
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
       apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
       rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
       (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
       apply Runs.evle ?hargs6886_26 ?hrun6886_26; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
       (on_goal 2 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
       (on_goal 2 => assumption))
    · nlinarith

end base

end E4

end Lax689794Proofs.Fun

end SourceModule72

-- Lax689794Proofs.Fun.E5Inst
section SourceModule73

/-! ### `Lax689794Proofs.Fun.E5Util` -/

/-!
# generic arithmetic and size lemmas used by the E5 layers

* sums of per-element costs (`sum_map_le_mul`, `sum_map_const`);
* `sz` of `take / drop / filter / map / append / perm` of lists;
* powers `t ^ d` of `t = s + 1` as atoms (`pw_le`).
-/

/-! ## sums -/

/-! ## powers of `t = s + 1` -/

/-! ## sizes of list operations -/

/-! ## `typical` does not lengthen -/

/-! ## reaching the library / E1 from an extension of `e1Δ` -/

/-! ### `Lax689794Proofs.Fun.E5Ext` -/

/-!
# the external functions E5 calls, as hypotheses

`E5` embeds `analyze … realJoin`; these call functions owned by other work packages:

| function | owner | id | shape of the hypothesis |
|---|---|---|---|
| `CT.norm` | E2 | `166` (`E5.idNorm`) | `Ext5.norm` : `Runs` for `sz c ≤ s`, cost `cNorm s`, plus `sz (norm c) ≤ sz c` |
| `decide (CT.key S a ≤ CT.key S b)` | E2 | `162` (`E5.idKeyLe`) | `Ext5.keyLe` |
| `CT.domCB` | E2 | `181` (`E5.idDomC`) | `Ext5.domC` (precondition `Ext5.PD`) |
| `CT.joinC` | E2 | `177` (`E5.idJoinC`) | `ExtJ` (precondition `PJ`, cost `cJ`) |
| `CT.introPlans` | E3 | passed at run time (first argument of `realIntro`) | `ExtIP` (precondition `PIP`, cost `cIP`) |

The E2 ids are those of the docstring table of `Fun/E2Defs.lean` (contract: the assembler must use them, or re-point
`E5.idNorm …`).  Every hypothesis has the same shape as the corresponding `E2`/`E3` theorem
(`E2.norm_runs`, `E2.keyLe_runs`, …): *for every `B` above the cost, the function runs within the cost*.  The cost functions
are abstract (`ℕ → ℕ` in the size bound `s`), so nothing here depends on the constants of E2/E3.
-/

/-! ### `Lax689794Proofs.Fun.E5A` -/

/-!
# E5 (layer A): small helpers, `AR.char`, `AR.toRT`, `RT.prof`, `RT.char`

Ids `448 …`:

| id | function | arguments |
|---|---|---|
| 448 `fNthD` | `List.getD` | `[xs, i, d]` |
| 449 `fCards` | `ns.map (·.bag.card)` | `[ns]` |
| 450 `fCharAR` | `AR.char` | `[r]` |
| 451 `fCharARL` | `AR.charL` | `[ks]` |
| 452 `fChainToRT` | `AR.chainToRT` | `[ns, ks]` |
| 453 `fToRT` | `AR.toRT` | `[r]` |
| 454 `fToRTL` | `AR.toRTL` | `[ks]` |
| 455 `fProf` | `RT.prof B t` | `[B, t]` |
| 456 `fProfL` | `RT.profL B ks` | `[B, ks]` |
| 457 `fChar` | `RT.char B t` (calls `norm`, id `E5.idNorm`) | `[B, t]` |

Cost shape: every function has cost `κ · (#nodes) · (s+1)^d` where `s` bounds the sizes of the arguments.
-/

/-! ## the terms -/

/-! ## counting runs of an analysis -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5B` -/

/-!
# E5 (layer B): `sortAR`, `analyzeNode`, `analyze`

Ids `460 …`:

| id | function | arguments |
|---|---|---|
| 460 `fKeyLeAR` | `decide (key S a.char ≤ key S b.char)` (comparison of `sortAR`) | `[S, a, b]` |
| 461 `fSortAR` | `sortAR` | `[S, ks]` |
| 462 `fPruned` | the predicate `p.2.isLeaf && decide (p.2.S ⊆ S)` | `[S, p]` |
| 463 `fNotPruned` | its negation | `[S, p]` |
| 464 `fFstP` / 465 `fSndP` | `p.1` / `p.2` (`map` callees) | `[_, p]` |
| 466 `fAnalyzeNode` | `analyzeNode` | `[Bd, X, kids]` |
| 467 `fAnalyze` | `analyze` | `[Bd, t]` |
| 468 `fAnalyzeL` | `analyzeL` | `[Bd, ks]` |

The recursion of `analyze` is charged per node: `Runs … fAnalyze … (cA E s · t.size)`.
-/

/-! ## sizes -/

/-! ## the comparison and the sort -/

/-! ### `Lax689794Proofs.Fun.E5C1` -/

/-!
# E5 (layer C1): chain surgery — `dupAfter`, `cutAt`, `addV`, `addJunk`, `branchRT`

Ids `470 …`:

| id | function | arguments |
|---|---|---|
| 470 `fDupAfter` | `dupAfter` | `[i, ns]` |
| 471 `fCutAt` | `cutAt` | `[y, w, c, ns]` |
| 472 `fInRng` | `decide (s ≤ i) && e.elim true (fun e => decide (i ≤ e))` | `[s, e, i]` |
| 473 `fAddVAux` | `addV` with a running index (`addVL`) | `[v, s, e, i, ns]` |
| 474 `fAddV` | `addV` | `[v, s, e, ns]` |
| 475 `fAddJunkAux` | `addJunk` with a running index (`addJunkL`) | `[x, br, i, ns]` |
| 476 `fAddJunk` | `addJunk` | `[x, br, ns]` |
| 477 `fBranchRT` | `branchRT` | `[v, chain, M]` |
| 478 `fNxt` | `l.getD (f + 1) 0`, computed by `drop` (no arithmetic on `f`) | `[f, l]` |

The Lean `mapIdx` is replaced by the recursion with a running index (`addVL`, `addJunkL`; `addV_eq`, `addJunk_eq`).
-/

/-! ## the Lean side: `addV`, `addJunk` with a running index -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5C2` -/

/-!
# E5 (layer C2): `processRun`, `applyKids`, `applyOpt`

Ids `480 …`:

| id | function | arguments |
|---|---|---|
| 480 `fMapP1` | `Option.map (· + 1)` | `[o]` |
| 481 `fEndStep` | the `endStep` of `processRun` | `[y, wp, w, ns]` |
| 482 `fPreStep` | the `preStep` of `processRun` | `[y, wp, pre, endS]` |
| 483 `fProcessRun` | `processRun` | `[v, pre, w, r]` |
| 484 `fApplyKids` | `applyKids` | `[v, ps, ks]` |
| 485 `fApplyOpt` | `applyOpt` | `[v, p, k]` |

The Lean `let`/`match` of `processRun` is exposed as `endStepL`, `preStepL` (`processRun_eq`).
Cost: `cPR s · wn w` where `wn` counts the nodes of the region plan.
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## witnesses are small -/

/-! ## sizes of the steps -/

/-! ## region plans: size measure -/

/-! ## sizes of the results -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5C3` -/

/-!
# E5 (layer C3): `applyAt`, `applyRun`, `applyPlan`

Ids `490 …`:

| id | function | arguments |
|---|---|---|
| 490 `fAttCut` | the cut of `applyAt` for an attach plan | `[y, wp, c, ns]` |
| 491 `fApplyAt` | `applyAt` | `[v, p, r]` |
| 492 `fModifyRun` | `modifyNth (applyRun v p rest) i` | `[v, p, rest, i, ks]` |
| 493 `fApplyRun` | `applyRun` | `[v, p, path, r]` |
| 494 `fApplyPlan` | `applyPlan` | `[v, N, Bd, path, p, t]` |

`applyPlan v N Bd path p t = (applyRun v p path (analyze Bd t)).toRT`.
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5R` -/

/-!
# E5 (layer R): `realIntro`

Ids `500 …`:

| id | function | arguments |
|---|---|---|
| 500 `fEntLeY` | `decide (y.foldr max 0 ≤ kmax)` | `[kmax, y]` |
| 501 `fEntLeL` | `decide (CT.maxEntryL ks ≤ kmax)` | `[kmax, ks]` |
| 502 `fEntLe` | `decide (c.maxEntry ≤ kmax)` | `[kmax, c]` |
| 503 `fPredIntro` | the predicate of `realIntro`'s `find?` (context `(target, kmax)`) | `[ctx, r]` |
| 504 `fRealIntro` | `realIntro` (the id of `introPlans` is the first argument) | `[ip, kmax, v, N, Bd, t, target]` |
-/

/-! ## the terms -/

/-! ## `maxEntry ≤ kmax` -/

/-! ### `Lax689794Proofs.Fun.E5D` -/

/-!
# E5 (layer D): `mergeChain`, `mergeAR`, `mergeKids`, `mergeReal`, `realJoin`

Ids `520 …`:

| id | function | arguments |
|---|---|---|
| 520 `fMergeChain` | `mergeChain` | `[na, nb, prev, path]` |
| 521 `fMergeAR` | `mergeAR` | `[a, b, target]` |
| 522 `fMergeKids` | `mergeKids` | `[ka, kb, tk]` |
| 523 `fMergeReal` | `mergeReal` | `[Bd, ta, tb, target]` |
| 524 `fPredJoin` | the predicate `fun d => domCB d target` of `realJoin` (context `target`) | `[target, d]` |
| 525 `fRealJoin` | `realJoin` | `[kmax, Bd, ta, tb, target]` |
| 526 `fFlagI` / 527 `fFlagJ` | the "first visit" flags of `mergeChain` | `[prev, i]` / `[prev, j]` |

The lattice path search is E1's `findPath` (id `E1D.fFindPath = 156`).
-/

/-! ## the Lean side -/

/-! ## the terms -/

/-! ## sizes -/

/-! ## size of the merged analysis -/

/-! ## chain cardinalities and the cost constants -/

/-! ## the lemmas -/

/-! ### `Lax689794Proofs.Fun.E5W` -/

/-!
# E5 (layer W): tuple-argument wrappers and the `Embeds` statements

Ids `530 …` (the functions of `Embeds` take *one* argument, the tuple):

| id | wrapper of | argument tuple |
|---|---|---|
| 530 `fAnalyzeP` | `analyze` | `(Bd, t)` |
| 531 `fCutAtP` | `cutAt` | `(y, w, c, ns)` |
| 532 `fApplyPlanP` | `applyPlan` | `(v, N, Bd, path, p, t)` |
| 533 `fMergeRealP` | `mergeReal` | `(Bd, ta, tb, target)` |
| 534 `fRealIntroP` | `realIntro` | `(ip, kmax, v, N, Bd, t, target)` (`ip` = id of `introPlans`) |
| 535 `fRealJoinP` | `realJoin` | `(kmax, Bd, ta, tb, target)` |

Tuples are right-nested pairs, `(a, b, c) = (a, (b, c))`.  Every `embeds_*` theorem is stated for an arbitrary table
`Δ'` extending `E5W.Δ` (equivalently `e5Δ`, see `E5Tbl`) and the hypothesis records `Ext5` (norm, key, domC),
`ExtIP` (introPlans), `ExtJ` (joinC), which the assembler instantiates by the theorems of WPs E2/E3.
The costs are `κ · (S+1)^d`-shaped in the size `S` of the argument (and, for `realIntro`/`realJoin`, of the list of plans/join
options), plus the symbolic costs of the external functions; see the docstrings.
-/

/-! ## the terms -/

/-! ## costs -/

/-! ## the `Embeds` statements -/

/-! ### `Lax689794Proofs.Fun.E5Tbl` -/

/-!
# E5: the table `e5Tbl` (ids `448 … 535`) and its assembly

`e5Tbl : ℕ → Option Tm` is the union of the layer tables `E5A … E5W` (disjoint ids), `e5Δ = layerΔ e1Δ 448 e5Tbl`
(the E1 functions are contained in it: E5 calls `typical`, `witnesses`, `findPath`).  `E5W.Δ = e5Δ` (`e5_eq`).

**How the assembler uses it.**  Let `T` be the assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `e1Tbl ⊑ T` and
`e5Tbl ⊑ T` then `e5Δ ⊑ layerΔ Lib.Δ 128 T` (`ext_asm`; `ext_orElse_left/right` for the two usual shapes of `T`), and every
theorem `embeds_* : … Δ' …` of `E5W`, stated for `Δ' ⊒ E5W.Δ`, applies to `Δ' := layerΔ Lib.Δ 128 T`.  External functions:
`CT.norm` (id `E5.idNorm = 166`), `decide (key S a ≤ key S b)` (`E5.idKeyLe = 162`), `CT.domCB` (`E5.idDomC = 181`),
`CT.joinC` (`E5.idJoinC = 177`) come from E2, `CT.introPlans` from E3 (its id is `ExtIP.ip`); they are hypotheses
(`Ext5`, `ExtJ`, `ExtIP` of `E5Ext`).
-/

/-! ### `Lax689794Proofs.Fun.E5Inst` -/

section

/-!
# E5: discharging the external hypotheses from the theorems of E2 and E3

`E5Ext` states what E5 needs from `norm`, `key`, `domCB`, `joinC` (E2) and `introPlans` (E3) as hypothesis records.  Here they
are *instantiated* by the proved theorems `E2.norm_runs_e12`, `E2.keyLe_runs`, `E2.domC_runs_e12`, `E2.joinC_runs_e12`,
`E3C.introPlans_runs` (with abstract costs equal to the thresholds of those theorems, so that the `Runs` facts are
`Runs.mono`-weakened).  Nothing of E5 depends on this file: it is the glue for the assembler.

* `ext5_e2 L` : `Ext5 Δ'` for every `Δ'` containing `e2Δ 152` and `e1Δ`; `Ext5.PD s a b := RB s L a ∧ RB s L b`
  (run sequences of length `≤ L`).
* `extJ_e2` : `ExtJ Δ'` (`PJ kmax a b := ∃ B0, a.Wf B0 kmax ∧ b.Wf B0 kmax`).
* `extIP_e3 …` : `ExtIP Δ'` (`ip = 325`) from `E3C.introPlans_runs`, for the parameters of that theorem.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

namespace Lax689794Proofs.Fun

namespace E5Inst

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5

/-- costs of the E2 functions used by E5, as functions of the size bound `s` -/
def cKeyE2 (s : ℕ) : ℕ := 1000 * (s + 1) ^ 2 + 100

def cNormE2 (s : ℕ) : ℕ := 14000 * (s + 1) ^ 5

def cDomE2 (L s : ℕ) : ℕ := (30 * s + 60 * 3 ^ (2 * L) + 100) * (2 * s) + 1000

/-! ## a worked assembly: E1 + E2 + E3 + E5 -/

end E5Inst

end Lax689794Proofs.Fun

end

end SourceModule73

-- Lax689794Proofs.Fun.E6bRun
section SourceModule74

/-! ### `Lax689794Proofs.Fun.E4Steps` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# the three table steps, with abstract size parameters

`forgetTable_runs`, `introTable_runs`, `joinTable_runs`: the cost is stated in terms of bounds on the input list
(`L` = length, `s` = size of every entry) and on the intermediate list; `E4Tables` instantiates them with the P1 bounds.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

theorem sq_lt_of_le {a b B : ℕ} (h : a ≤ b) (hb : (b + 2) ^ 2 < B) : (a + 2) ^ 2 < B :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hb

theorem sum_map_le_aux {α : Type} (f : α → ℕ) (c : ℕ) (l : List α) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem sz_forgetC_le (x : ℕ) (c : CT) : sz (CT.forgetC x c) ≤ sz c := by
  unfold CT.forgetC
  exact le_trans (E2.sz_norm_le _) (E2.sz_relabel_le x c)

/-- the cost of the forget step -/
def forgetCostF (s L : ℕ) : ℕ := 7300 * (s + 1) ^ 5 * (L + 1) ^ 2

/-- the cost of the introduce step -/
def introCostF (Ci Lg L sOut Lp : ℕ) : ℕ := L * (Ci + 10 * Lg + 100) + 100 + 60 * (sOut + 1) * (Lp + 1) ^ 2

/-- the cost of the join step -/
def joinCostF (Cj La Lb Lj sOut : ℕ) : ℕ :=
  La * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) + 100 + 60 * (sOut + 1) * (La * (Lb * Lj) + 1) ^ 2

section steps

variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)

include hΔ

/-- **forget step**: `forgetTable x T = dedup (map (forgetC x) T)` with entries of size `≤ s`, `|T| ≤ L`. -/
theorem forgetTable_runs (x : ℕ) (T : List CT) (s L : ℕ) (hs : ∀ c ∈ T, sz c ≤ s) (hL : T.length ≤ L)
    (hB : (forgetCostF s L + 2) ^ 2 < B) :
    Runs Δ' B fForgetTable [toVal x, toVal T] (toVal (forgetTable x T)) (forgetCostF s L) := by
  unfold forgetCostF at hB ⊢
  have hQ : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hQs : s + 1 ≤ (s + 1) ^ 5 := by
    calc s + 1 = (s + 1) ^ 1 := (pow_one _).symm
      _ ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hCpos : 1 ≤ 7300 * (s + 1) ^ 5 * (L + 1) ^ 2 := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hB1 : 1 < B := by
    have := hB; nlinarith [Nat.pow_le_pow_left (show 2 ≤ 7300 * (s + 1) ^ 5 * (L + 1) ^ 2 + 2 by omega) 2]
  have hB500 : 500 < B := by
    have h1 : 7300 ≤ 7300 * (s + 1) ^ 5 * (L + 1) ^ 2 := by
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h2 : (7300 + 2) ^ 2 ≤ (7300 * (s + 1) ^ 5 * (L + 1) ^ 2 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hf : ∀ a ∈ T, Runs Δ' B E2.fForgetC [toVal x, toVal a] (toVal (CT.forgetC x a)) (7000 * (s + 1) ^ 5) := by
    intro a ha
    refine E2.forgetC_runs_fits hΔ.e2 hΔ.e1 B x a s (hs a ha) ?_
    refine sq_lt_of_le ?_ hB
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hmap := map_runs hΔ.l1 B E2.fForgetC (toVal x) (CT.forgetC x) (fun _ => 7000 * (s + 1) ^ 5) T hf
  have hsum : (T.map (fun _ => 7000 * (s + 1) ^ 5)).sum = T.length * (7000 * (s + 1) ^ 5) := by simp
  rw [hsum] at hmap
  have hs' : ∀ a ∈ T.map (CT.forgetC x), sz a ≤ s := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact le_trans (sz_forgetC_le x c) (hs c hc)
  have hdd := Lib2.dedup_runs hΔ.l2 B hB1 s (T.map (CT.forgetC x)) hs'
  rw [List.length_map] at hdd
  have hid : E2.fForgetC < B := by show 169 < B; omega
  refine Runs.mk (hΔ.e4 _ _ Δ_forgetTable) ?_
  unfold forgetTable
  apply EvLe.mono
  · (apply Runs.evle ?hargs4356_0 ?hrun4356_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs4356_2 ?hrun4356_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
     (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · have hm : T.length + 1 ≤ L + 1 := by omega
    have e1 : (T.length + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left hm 2
    have e2 : (s + 1) * (T.length + 1) ^ 2 ≤ (s + 1) ^ 5 * (L + 1) ^ 2 := Nat.mul_le_mul hQs e1
    have e3 : T.length * (7000 * (s + 1) ^ 5) ≤ L * (7000 * (s + 1) ^ 5) := Nat.mul_le_mul_right _ hL
    have e4 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    have e5 : L * (7000 * (s + 1) ^ 5) ≤ 7000 * (s + 1) ^ 5 * (L + 1) ^ 2 := by nlinarith
    nlinarith

/-- **introduce step**: `introTable kmax v N T = dedup (T.flatMap (introC kmax v N))`. -/
theorem introTable_runs (kmax v : ℕ) (N Bs : Finset ℕ) (T : List CT) (U Ci Lg L sOut Lp : ℕ)
    (hT : ∀ t ∈ T, t.Wf Bs kmax) (hsz : ∀ t ∈ T, sz t ≤ U) (hmx : ∀ t ∈ T, mx t ≤ U)
    (hv : v ≤ U) (hN : N.card ≤ U) (hk : kmax ≤ U)
    (hCi : E3C.introCCost (U + 1) (Bs.card + kmax + 2) ≤ Ci)
    (hLg : ∀ t ∈ T, (introC kmax v N t).length ≤ Lg) (hL : T.length ≤ L)
    (hout : ∀ e ∈ T.flatMap (introC kmax v N), sz e ≤ sOut)
    (hLp : (T.flatMap (introC kmax v N)).length ≤ Lp)
    (hB : (introCostF Ci Lg L sOut Lp + 2) ^ 2 < B) :
    Runs Δ' B fIntroTable [toVal kmax, toVal v, toVal N, toVal T] (toVal (introTable kmax v N T))
      (introCostF Ci Lg L sOut Lp) := by
  unfold introCostF at hB ⊢
  set COST := L * (Ci + 10 * Lg + 100) + 100 + 60 * (sOut + 1) * (Lp + 1) ^ 2 with hCOST
  have hC100 : 100 ≤ COST := by omega
  have hB1 : 1 < B := by
    have := Nat.pow_le_pow_left (show 2 ≤ COST + 2 by omega) 2
    omega
  have hB500 : 500 < B := by
    have h2 : (100 + 2) ^ 2 ≤ (COST + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hf : ∀ t ∈ T, Runs Δ' B fIntroCb [toVal (kmax, v, N), toVal t] (toVal (introC kmax v N t))
      (Ci + 30) := by
    intro t ht
    have hL1 : 1 ≤ L := le_trans (List.length_pos_of_mem ht) hL
    have hle : Ci + 40 + 2 ≤ COST + 2 := by
      have : Ci ≤ L * (Ci + 10 * Lg + 100) := by nlinarith
      omega
    have hb2 : E3C.introCCost (U + 1) (Bs.card + kmax + 2) + 40 < B := by
      have h3 := Nat.pow_le_pow_left hle 2
      have h4 : Ci + 40 + 2 ≤ (Ci + 40 + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    exact (introCb_runs hΔ B kmax v N Bs t (hT t ht) U (hsz t ht) (hmx t ht) hv hN hk hb2).mono
      (by omega)
  have hflat := flatMap_runs hΔ.l1 B fIntroCb (toVal (kmax, v, N)) (introC kmax v N) (fun _ => Ci + 30) T hf
  have hsum : (T.map (fun a => Ci + 30 + 10 * (introC kmax v N a).length + 20)).sum ≤
      T.length * (Ci + 10 * Lg + 100) := by
    refine le_trans (sum_map_le_aux _ (Ci + 10 * Lg + 100) T ?_) le_rfl
    intro a ha
    have := hLg a ha
    omega
  have hdd := Lib2.dedup_runs hΔ.l2 B hB1 sOut (T.flatMap (introC kmax v N)) hout
  have hid : fIntroCb < B := by show 389 < B; omega
  refine Runs.mk (hΔ.e4 _ _ Δ_introTable) ?_
  unfold introTable
  simp only [toVal_pair] at hflat
  apply EvLe.mono
  · (apply Runs.evle ?hargs8034_0 ?hrun8034_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs8034_2 ?hrun8034_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.var);
     (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · have e1 : T.length * (Ci + 10 * Lg + 100) ≤ L * (Ci + 10 * Lg + 100) := Nat.mul_le_mul_right _ hL
    have e2 : (T.flatMap (introC kmax v N)).length + 1 ≤ Lp + 1 := by omega
    have e3 : (sOut + 1) * ((T.flatMap (introC kmax v N)).length + 1) ^ 2 ≤ (sOut + 1) * (Lp + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e2 2)
    nlinarith

/-- the inner `flatMap` callee of the join step: `joinC kmax ca cb` -/
theorem joinInner_runs (kmax : ℕ) (B0 : Finset ℕ) (ca cb : CT) (ha : ca.Wf B0 kmax) (hb : cb.Wf B0 kmax)
    (s Cj : ℕ) (hsa : sz ca ≤ s) (hsb : sz cb ≤ s)
    (hCj : 14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) ≤ Cj) (hB : (Cj + 40) ^ 2 < B) :
    Runs Δ' B fJoinInner [toVal (kmax, ca), toVal cb] (toVal (joinC kmax ca cb)) (Cj + 30) := by
  have h := E2.joinC_runs_fits hΔ.e2 hΔ.e1 B ha hb s hsa hsb
    (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB)
  refine Runs.mk (hΔ.e4 _ _ Δ_joinInner) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply Runs.evle ?hargs9045_0 ?hrun9045_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

/-- the outer `flatMap` callee: `Tb.flatMap (joinC kmax ca ·)` -/
theorem joinOuter_runs (kmax : ℕ) (B0 : Finset ℕ) (ca : CT) (Tb : List CT) (ha : ca.Wf B0 kmax)
    (hb : ∀ cb ∈ Tb, cb.Wf B0 kmax) (s Cj Lb Lj : ℕ) (hsa : sz ca ≤ s) (hsb : ∀ cb ∈ Tb, sz cb ≤ s)
    (hCj : 14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) ≤ Cj)
    (hLj : ∀ cb ∈ Tb, (joinC kmax ca cb).length ≤ Lj) (hLb : Tb.length ≤ Lb)
    (hB : (Cj + 40) ^ 2 < B) (hB500 : 500 < B) :
    Runs Δ' B fJoinOuter [toVal (kmax, Tb), toVal ca] (toVal (Tb.flatMap (fun cb => joinC kmax ca cb)))
      (Lb * (Cj + 10 * Lj + 50) + 40) := by
  have hf : ∀ cb ∈ Tb, Runs Δ' B fJoinInner [toVal (kmax, ca), toVal cb] (toVal (joinC kmax ca cb)) (Cj + 30) :=
    fun cb hcb => joinInner_runs hΔ B kmax B0 ca cb ha (hb cb hcb) s Cj hsa (hsb cb hcb) hCj hB
  have hflat := flatMap_runs hΔ.l1 B fJoinInner (toVal (kmax, ca)) (fun cb => joinC kmax ca cb)
    (fun _ => Cj + 30) Tb hf
  have hsum : (Tb.map (fun cb => Cj + 30 + 10 * (joinC kmax ca cb).length + 20)).sum ≤
      Tb.length * (Cj + 10 * Lj + 50) := by
    refine sum_map_le_aux _ (Cj + 10 * Lj + 50) Tb ?_
    intro a ha
    have := hLj a ha
    omega
  have hid : fJoinInner < B := by show 391 < B; omega
  refine Runs.mk (hΔ.e4 _ _ Δ_joinOuter) ?_
  simp only [toVal_pair] at hflat ⊢
  apply EvLe.mono
  · (apply Runs.evle ?hargs10429_0 ?hrun10429_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · have e1 : Tb.length * (Cj + 10 * Lj + 50) ≤ Lb * (Cj + 10 * Lj + 50) := Nat.mul_le_mul_right _ hLb
    omega

/-- **join step**: `joinTable kmax Ta Tb = dedup (Ta.flatMap fun ca => Tb.flatMap (joinC kmax ca ·))`. -/
theorem joinTable_runs (kmax : ℕ) (B0 : Finset ℕ) (Ta Tb : List CT) (s Cj La Lb Lj sOut : ℕ)
    (ha : ∀ a ∈ Ta, a.Wf B0 kmax) (hb : ∀ b ∈ Tb, b.Wf B0 kmax)
    (hsa : ∀ a ∈ Ta, sz a ≤ s) (hsb : ∀ b ∈ Tb, sz b ≤ s)
    (hCj : 14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) ≤ Cj)
    (hLj : ∀ a ∈ Ta, ∀ b ∈ Tb, (joinC kmax a b).length ≤ Lj) (hLa : Ta.length ≤ La) (hLb : Tb.length ≤ Lb)
    (hLa1 : 1 ≤ La) (hLb1 : 1 ≤ Lb)
    (hout : ∀ e ∈ Ta.flatMap (fun ca => Tb.flatMap (fun cb => joinC kmax ca cb)), sz e ≤ sOut)
    (hB : (joinCostF Cj La Lb Lj sOut + 2) ^ 2 < B) :
    Runs Δ' B fJoinTable [toVal kmax, toVal Ta, toVal Tb]
      (toVal (joinTable kmax Ta Tb)) (joinCostF Cj La Lb Lj sOut) := by
  unfold joinCostF at hB ⊢
  set COST := La * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) + 100 +
        60 * (sOut + 1) * (La * (Lb * Lj) + 1) ^ 2 with hCOST
  have hC100 : 100 ≤ COST := by omega
  have hB1 : 1 < B := by
    have := Nat.pow_le_pow_left (show 2 ≤ COST + 2 by omega) 2
    omega
  have hB500 : 500 < B := by
    have h2 : (100 + 2) ^ 2 ≤ (COST + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hLb' : Lb * (Cj + 10 * Lj + 50) ≥ Cj := by nlinarith
  have hLa' : La * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) ≥ Cj + 40 := by
    have : Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20 ≤
        La * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) := Nat.le_mul_of_pos_left _ hLa1
    omega
  have hb2 : (Cj + 40) ^ 2 < B := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB
  have hf : ∀ a ∈ Ta, Runs Δ' B fJoinOuter [toVal (kmax, Tb), toVal a]
      (toVal (Tb.flatMap (fun cb => joinC kmax a cb))) (Lb * (Cj + 10 * Lj + 50) + 40) := by
    intro a haT
    exact joinOuter_runs hΔ B kmax B0 a Tb (ha a haT) hb s Cj Lb Lj (hsa a haT) hsb hCj (hLj a haT) hLb hb2 hB500
  have hflat := flatMap_runs hΔ.l1 B fJoinOuter (toVal (kmax, Tb))
    (fun a => Tb.flatMap (fun cb => joinC kmax a cb)) (fun _ => Lb * (Cj + 10 * Lj + 50) + 40) Ta hf
  have hlen : ∀ a ∈ Ta, (Tb.flatMap (fun cb => joinC kmax a cb)).length ≤ Lb * Lj := by
    intro a haT
    refine le_trans (length_flatMap_le (n := Lj) (fun b hbT => hLj a haT b hbT)) ?_
    exact Nat.mul_le_mul_right _ hLb
  have hsum : (Ta.map (fun a => Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Tb.flatMap (fun cb => joinC kmax a cb)).length + 20)).sum ≤
      Ta.length * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) := by
    refine sum_map_le_aux _ _ Ta ?_
    intro a haT
    have := hlen a haT
    omega
  have hlenp : (Ta.flatMap (fun ca => Tb.flatMap (fun cb => joinC kmax ca cb))).length ≤ La * (Lb * Lj) :=
    le_trans (length_flatMap_le (n := Lb * Lj) hlen) (Nat.mul_le_mul_right _ hLa)
  have hdd := Lib2.dedup_runs hΔ.l2 B hB1 sOut (Ta.flatMap (fun ca => Tb.flatMap (fun cb => joinC kmax ca cb))) hout
  have hid : fJoinOuter < B := by show 392 < B; omega
  refine Runs.mk (hΔ.e4 _ _ Δ_joinTable) ?_
  unfold joinTable
  simp only [toVal_pair] at hflat ⊢
  apply EvLe.mono
  · (apply Runs.evle ?hargs13763_0 ?hrun13763_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs13763_2 ?hrun13763_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.var); (on_goal 7 => apply EvLe.var);
     (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.var);
     (on_goal 11 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · have e1 : Ta.length * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) ≤
        La * (Lb * (Cj + 10 * Lj + 50) + 40 + 10 * (Lb * Lj) + 20) := Nat.mul_le_mul_right _ hLa
    have e2 : (Ta.flatMap (fun ca => Tb.flatMap (fun cb => joinC kmax ca cb))).length + 1 ≤ La * (Lb * Lj) + 1 := by omega
    have e3 : (sOut + 1) * ((Ta.flatMap (fun ca => Tb.flatMap (fun cb => joinC kmax ca cb))).length + 1) ^ 2 ≤
        (sOut + 1) * (La * (Lb * Lj) + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e2 2)
    nlinarith

end steps

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Arith` -/

section

set_option linter.unusedSectionVars false

/-!
# the arithmetic of the per-node cost bound

`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.  With `Y = (k+2)^3 ≥ 8` every polynomial factor `128 Y + 1`, every numeral
constant and every quantity `L = 2^(a Y)` is a power of two, so each node bound is a chain of `2^_ ≤ 2^_`.
All lemmas are stated for an abstract `Y ≥ 8` (the exponent shapes are the ones the P1 bounds have).
-/

namespace Lax689794Proofs.Fun

namespace E4

theorem pw_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h

theorem lin_two_pow (Y : ℕ) (hY : 1 ≤ Y) : 128 * Y + 1 ≤ 2 ^ (9 * Y) := by
  have h1 : Y < 2 ^ Y := Nat.lt_two_pow_self
  have h2 : 128 * Y + 1 ≤ 2 ^ 8 * 2 ^ Y := by omega
  calc 128 * Y + 1 ≤ 2 ^ 8 * 2 ^ Y := h2
    _ = 2 ^ (8 + Y) := by rw [pow_add]
    _ ≤ 2 ^ (9 * Y) := pw_le (by omega)

theorem sq_two_pow (a : ℕ) : (2 ^ a + 1) ^ 2 ≤ 2 ^ (2 * a + 2) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 2 ^ a + 1 ≤ 2 * 2 ^ a := by omega
  calc (2 ^ a + 1) ^ 2 ≤ (2 * 2 ^ a) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 2 ^ (2 * a + 2) := by ring

theorem Q_ge (M : ℕ) : 1 ≤ (M + 1) ^ 15 := Nat.one_le_pow _ _ (by omega)

/-- `t ≤ 2^e` with `e ≤ 3990 Y` gives `t ≤ Q · R` (the common ceiling `Q = (M+1)^15`, `R = 2^(3990 Y)`) -/
theorem to_ceiling {t e Y : ℕ} (M : ℕ) (h : t ≤ 2 ^ e) (he : e ≤ 3990 * Y) :
    t ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) :=
  le_trans (le_trans h (pw_le he)) (Nat.le_mul_of_pos_left _ (Q_ge M))

theorem ceiling_sum {Y M : ℕ} (hY : 1 ≤ Y) {S : ℕ} (hS : S ≤ 8 * ((M + 1) ^ 15 * 2 ^ (3990 * Y))) :
    S ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  have h1 : 8 * ((M + 1) ^ 15 * 2 ^ (3990 * Y)) = (M + 1) ^ 15 * 2 ^ (3990 * Y + 3) := by rw [pow_add]; ring
  have h2 : 2 ^ (3990 * Y + 3) ≤ 2 ^ (4000 * Y) := pw_le (by omega)
  calc S ≤ 8 * ((M + 1) ^ 15 * 2 ^ (3990 * Y)) := hS
    _ = (M + 1) ^ 15 * 2 ^ (3990 * Y + 3) := h1
    _ ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := Nat.mul_le_mul_left _ h2

theorem const_le_ceiling (M Y c e : ℕ) (hc : c ≤ 2 ^ e) (he : e ≤ 3990 * Y) :
    c ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := to_ceiling M hc he

/-! ### forget node -/

theorem forget_node (Y M : ℕ) (hY : 8 ≤ Y) :
    200 + 7300 * (128 * Y + 1) ^ 5 * (2 ^ (96 * Y) + 1) ^ 2 ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  have a1 : (128 * Y + 1) ^ 5 ≤ 2 ^ (45 * Y) := by
    calc (128 * Y + 1) ^ 5 ≤ (2 ^ (9 * Y)) ^ 5 := Nat.pow_le_pow_left (lin_two_pow Y (by omega)) 5
      _ = 2 ^ (45 * Y) := by rw [← pow_mul]; ring_nf
  have a2 := sq_two_pow (96 * Y)
  have a3 : 7300 * (128 * Y + 1) ^ 5 * (2 ^ (96 * Y) + 1) ^ 2 ≤ 2 ^ (13 + 45 * Y + (2 * (96 * Y) + 2)) := by
    calc 7300 * (128 * Y + 1) ^ 5 * (2 ^ (96 * Y) + 1) ^ 2 ≤ 2 ^ 13 * 2 ^ (45 * Y) * 2 ^ (2 * (96 * Y) + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) a1) a2
      _ = 2 ^ (13 + 45 * Y + (2 * (96 * Y) + 2)) := by rw [← pow_add, ← pow_add]
  have a4 := to_ceiling (Y := Y) M a3 (by omega)
  have a5 : 200 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) :=
    const_le_ceiling M Y 200 8 (by norm_num) (by omega)
  refine ceiling_sum (by omega) ?_
  omega

/-! ### intro node -/

theorem intro_node (Y M X : ℕ) (hY : 8 ≤ Y) (hX : X ≤ Y) :
    200 + 60 * M ^ 2 + X * (28 * M + 120) +
      (2 ^ (96 * Y) * (10 ^ 16 * (128 * Y + M + 1) ^ 15 * 2 ^ (3456 * Y) + 10 * 2 ^ (1728 * Y) + 100) + 100 +
        60 * (128 * Y + 1) * (2 ^ (1824 * Y) + 1) ^ 2) ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  have hQ := Q_ge M
  have hY2 : Y < 2 ^ Y := Nat.lt_two_pow_self
  -- 60 M^2
  have t2 : 60 * M ^ 2 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := by
    have h1 : M ^ 2 ≤ (M + 1) ^ 15 := le_trans (Nat.pow_le_pow_left (Nat.le_succ M) 2)
      (Nat.pow_le_pow_right (by omega) (by norm_num))
    have h2 : 60 ≤ 2 ^ (3990 * Y) := le_trans (by norm_num : 60 ≤ 2 ^ 6) (pw_le (by omega))
    calc 60 * M ^ 2 ≤ 2 ^ (3990 * Y) * (M + 1) ^ 15 := Nat.mul_le_mul h2 h1
      _ = _ := by ring
  -- X (28 M + 120)
  have t3 : X * (28 * M + 120) ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := by
    have h1 : 28 * M + 120 ≤ 2 ^ 7 * (M + 1) ^ 15 := by
      have : M + 1 ≤ (M + 1) ^ 15 := by
        calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
          _ ≤ (M + 1) ^ 15 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h2 : X ≤ 2 ^ Y := le_trans hX (le_of_lt hY2)
    calc X * (28 * M + 120) ≤ 2 ^ Y * (2 ^ 7 * (M + 1) ^ 15) := Nat.mul_le_mul h2 h1
      _ = (M + 1) ^ 15 * 2 ^ (Y + 7) := by rw [pow_add]; ring
      _ ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := Nat.mul_le_mul_left _ (pw_le (by omega))
  -- the introC term
  have hb : 128 * Y + M + 1 ≤ 2 ^ (9 * Y) * (M + 1) := by
    have h1 := lin_two_pow Y (by omega)
    have h2 : 128 * Y + M + 1 ≤ (128 * Y + 1) * (M + 1) := by nlinarith
    exact le_trans h2 (Nat.mul_le_mul_right _ h1)
  have t4 : 2 ^ (96 * Y) * (10 ^ 16 * (128 * Y + M + 1) ^ 15 * 2 ^ (3456 * Y)) ≤
      (M + 1) ^ 15 * 2 ^ (3990 * Y) := by
    have h1 : (128 * Y + M + 1) ^ 15 ≤ 2 ^ (135 * Y) * (M + 1) ^ 15 := by
      calc (128 * Y + M + 1) ^ 15 ≤ (2 ^ (9 * Y) * (M + 1)) ^ 15 := Nat.pow_le_pow_left hb 15
        _ = 2 ^ (135 * Y) * (M + 1) ^ 15 := by rw [mul_pow, ← pow_mul]; ring_nf
    have h2 : 10 ^ 16 ≤ 2 ^ 54 := by norm_num
    calc 2 ^ (96 * Y) * (10 ^ 16 * (128 * Y + M + 1) ^ 15 * 2 ^ (3456 * Y))
        ≤ 2 ^ (96 * Y) * (2 ^ 54 * (2 ^ (135 * Y) * (M + 1) ^ 15) * 2 ^ (3456 * Y)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h1))
      _ = (M + 1) ^ 15 * 2 ^ (96 * Y + 54 + 135 * Y + 3456 * Y) := by ring
      _ ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := Nat.mul_le_mul_left _ (pw_le (by omega))
  have t5 : 2 ^ (96 * Y) * (10 * 2 ^ (1728 * Y)) ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := by
    have : 2 ^ (96 * Y) * (10 * 2 ^ (1728 * Y)) ≤ 2 ^ (96 * Y) * (2 ^ 4 * 2 ^ (1728 * Y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
    refine to_ceiling M (le_trans this (le_of_eq ?_)) (e := 96 * Y + (4 + 1728 * Y)) (by omega)
    ring
  have t6 : 2 ^ (96 * Y) * 100 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := by
    have : 2 ^ (96 * Y) * 100 ≤ 2 ^ (96 * Y) * 2 ^ 7 :=
      Nat.mul_le_mul_left _ (by norm_num)
    refine to_ceiling M (le_trans this (le_of_eq ?_)) (e := 96 * Y + 7) (by omega)
    ring
  have t8 : 60 * (128 * Y + 1) * (2 ^ (1824 * Y) + 1) ^ 2 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := by
    have a1 := lin_two_pow Y (by omega)
    have a2 := sq_two_pow (1824 * Y)
    have : 60 * (128 * Y + 1) * (2 ^ (1824 * Y) + 1) ^ 2 ≤ 2 ^ 6 * 2 ^ (9 * Y) * 2 ^ (2 * (1824 * Y) + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) a1) a2
    refine to_ceiling M (le_trans this (le_of_eq ?_)) (e := 6 + 9 * Y + (2 * (1824 * Y) + 2)) (by omega)
    rw [← pow_add, ← pow_add]
  have t1 : 200 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := const_le_ceiling M Y 200 8 (by norm_num) (by omega)
  have t7 : 100 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := const_le_ceiling M Y 100 7 (by norm_num) (by omega)
  refine ceiling_sum (by omega) ?_
  have e : 2 ^ (96 * Y) * (10 ^ 16 * (128 * Y + M + 1) ^ 15 * 2 ^ (3456 * Y) + 10 * 2 ^ (1728 * Y) + 100) =
      2 ^ (96 * Y) * (10 ^ 16 * (128 * Y + M + 1) ^ 15 * 2 ^ (3456 * Y)) + 2 ^ (96 * Y) * (10 * 2 ^ (1728 * Y)) +
        2 ^ (96 * Y) * 100 := by ring
  rw [e]
  omega

/-! ### join node -/

theorem join_node (Y M : ℕ) (hY : 8 ≤ Y) :
    200 + (2 ^ (96 * Y) * (2 ^ (96 * Y) * (14000 * (128 * Y + 1) * 2 ^ (1296 * Y) + 10 * 2 ^ (432 * Y) + 50) + 40 +
        10 * (2 ^ (96 * Y) * 2 ^ (432 * Y)) + 20) + 100 +
      60 * (128 * Y + 1) * (2 ^ (96 * Y) * (2 ^ (96 * Y) * 2 ^ (432 * Y)) + 1) ^ 2) ≤
      (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  have hl := lin_two_pow Y (by omega)
  -- the join cost of one call
  have c1 : 14000 * (128 * Y + 1) * 2 ^ (1296 * Y) ≤ 2 ^ (1305 * Y + 14) := by
    calc 14000 * (128 * Y + 1) * 2 ^ (1296 * Y) ≤ 2 ^ 14 * 2 ^ (9 * Y) * 2 ^ (1296 * Y) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hl)
      _ = 2 ^ (1305 * Y + 14) := by rw [← pow_add, ← pow_add]; ring_nf
  have c1' : 10 * 2 ^ (432 * Y) ≤ 2 ^ (1305 * Y + 14) := by
    calc 10 * 2 ^ (432 * Y) ≤ 2 ^ 4 * 2 ^ (432 * Y) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (4 + 432 * Y) := by rw [← pow_add]
      _ ≤ 2 ^ (1305 * Y + 14) := pw_le (by omega)
  have c1'' : 50 ≤ 2 ^ (1305 * Y + 14) := le_trans (by norm_num : 50 ≤ 2 ^ 6) (pw_le (by omega))
  have cs : 14000 * (128 * Y + 1) * 2 ^ (1296 * Y) + 10 * 2 ^ (432 * Y) + 50 ≤ 2 ^ (1305 * Y + 16) := by
    have : 2 ^ (1305 * Y + 16) = 4 * 2 ^ (1305 * Y + 14) := by rw [pow_add, pow_add]; ring
    omega
  -- La * Cs
  have c2a : 2 ^ (96 * Y) * (14000 * (128 * Y + 1) * 2 ^ (1296 * Y) + 10 * 2 ^ (432 * Y) + 50) ≤
      2 ^ (1401 * Y + 16) := by
    calc _ ≤ 2 ^ (96 * Y) * 2 ^ (1305 * Y + 16) := Nat.mul_le_mul_left _ cs
      _ = 2 ^ (1401 * Y + 16) := by rw [← pow_add]; ring_nf
  have c2b : 10 * (2 ^ (96 * Y) * 2 ^ (432 * Y)) ≤ 2 ^ (1401 * Y + 16) := by
    calc 10 * (2 ^ (96 * Y) * 2 ^ (432 * Y)) ≤ 2 ^ 4 * (2 ^ (96 * Y) * 2 ^ (432 * Y)) :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (4 + (96 * Y + 432 * Y)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (1401 * Y + 16) := pw_le (by omega)
  have c2c : 40 ≤ 2 ^ (1401 * Y + 16) := le_trans (by norm_num : 40 ≤ 2 ^ 6) (pw_le (by omega))
  have c2d : 20 ≤ 2 ^ (1401 * Y + 16) := le_trans (by norm_num : 20 ≤ 2 ^ 5) (pw_le (by omega))
  have c2 : 2 ^ (96 * Y) * (14000 * (128 * Y + 1) * 2 ^ (1296 * Y) + 10 * 2 ^ (432 * Y) + 50) + 40 +
        10 * (2 ^ (96 * Y) * 2 ^ (432 * Y)) + 20 ≤ 2 ^ (1401 * Y + 18) := by
    have : 2 ^ (1401 * Y + 18) = 4 * 2 ^ (1401 * Y + 16) := by rw [pow_add, pow_add]; ring
    omega
  have c3 : 2 ^ (96 * Y) * (2 ^ (96 * Y) * (14000 * (128 * Y + 1) * 2 ^ (1296 * Y) + 10 * 2 ^ (432 * Y) + 50) + 40 +
        10 * (2 ^ (96 * Y) * 2 ^ (432 * Y)) + 20) ≤ 2 ^ (1497 * Y + 18) := by
    calc _ ≤ 2 ^ (96 * Y) * 2 ^ (1401 * Y + 18) := Nat.mul_le_mul_left _ c2
      _ = 2 ^ (1497 * Y + 18) := by rw [← pow_add]; ring_nf
  have c4 : 60 * (128 * Y + 1) * (2 ^ (96 * Y) * (2 ^ (96 * Y) * 2 ^ (432 * Y)) + 1) ^ 2 ≤
      2 ^ (1259 * Y + 8) := by
    have e : 2 ^ (96 * Y) * (2 ^ (96 * Y) * 2 ^ (432 * Y)) = 2 ^ (624 * Y) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e]
    have a2 := sq_two_pow (624 * Y)
    calc 60 * (128 * Y + 1) * (2 ^ (624 * Y) + 1) ^ 2 ≤ 2 ^ 6 * 2 ^ (9 * Y) * 2 ^ (2 * (624 * Y) + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hl) a2
      _ = 2 ^ (6 + 9 * Y + (2 * (624 * Y) + 2)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (1259 * Y + 8) := pw_le (by omega)
  have d1 := to_ceiling (Y := Y) M c3 (by omega)
  have d2 := to_ceiling (Y := Y) M c4 (by omega)
  have d3 : 100 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := const_le_ceiling M Y 100 7 (by norm_num) (by omega)
  have d4 : 200 ≤ (M + 1) ^ 15 * 2 ^ (3990 * Y) := const_le_ceiling M Y 200 8 (by norm_num) (by omega)
  refine ceiling_sum (by omega) ?_
  omega

/-! ### the same bounds in terms of the step-cost functions -/

theorem forget_node' (Y M : ℕ) (hY : 8 ≤ Y) :
    200 + forgetCostF (128 * Y) (2 ^ (96 * Y)) ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  unfold forgetCostF; exact forget_node Y M hY

theorem intro_node' (Y M X : ℕ) (hY : 8 ≤ Y) (hX : X ≤ Y) :
    200 + 60 * M ^ 2 + X * (28 * M + 120) +
      introCostF (10 ^ 16 * (128 * Y + M + 1) ^ 15 * 2 ^ (3456 * Y)) (2 ^ (1728 * Y)) (2 ^ (96 * Y)) (128 * Y)
        (2 ^ (1824 * Y)) ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  unfold introCostF; exact intro_node Y M X hY hX

theorem join_node' (Y M : ℕ) (hY : 8 ≤ Y) :
    200 + joinCostF (14000 * (128 * Y + 1) * 2 ^ (1296 * Y)) (2 ^ (96 * Y)) (2 ^ (96 * Y)) (2 ^ (432 * Y))
      (128 * Y) ≤ (M + 1) ^ 15 * 2 ^ (4000 * Y) := by
  unfold joinCostF; exact join_node Y M hY

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Asm` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# E4 (3b): the three recursion steps of `fTables`, with the callee facts as hypotheses

Small contexts (no numerics), so that `ev_run` and its `simp` side goals are fast.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

section asm

variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)

include hΔ

theorem forget_assemble (x : List ℕ) (k y : ℕ) (c : NT) (T R : List CT) (Cc CF C : ℕ) (hB : 500 < B)
    (IH : Runs Δ' B fTables [toVal x, toVal k, toVal c] (toVal T) Cc)
    (hF : Runs Δ' B fForgetTable [toVal y, toVal T] (toVal R) CF) (hC : 60 + Cc + CF ≤ C) :
    Runs Δ' B fTables [toVal x, toVal k, toVal (NT.forget y c)] (toVal R) C := by
  refine Runs.mk (hΔ.e4 _ _ Δ_tables) ?_
  simp only [toVal_nt_forget]
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
     apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
     rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
     (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp;
     apply Runs.evle ?hargs27483_26 ?hrun27483_26; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply Runs.evle ?hargs27483_32 ?hrun27483_32);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 12 => exact EvLL.nil); (on_goal 7 => rfl);
     (on_goal 7 => rfl); (on_goal 7 => rfl); (on_goal 7 => assumption);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem intro_assemble (x : List ℕ) (k v : ℕ) (c : NT) (T R : List CT) (N : Finset ℕ) (Cc Cbag Cnb CI C : ℕ)
    (hB : 500 < B) (hk : k + 1 < B)
    (IH : Runs Δ' B fTables [toVal x, toVal k, toVal c] (toVal T) Cc)
    (hbag : Runs Δ' B fNtBag [toVal c] (toVal c.bag) Cbag)
    (hnb : Runs Δ' B fNbrs [toVal x, toVal v, toVal c.bag] (toVal N) Cnb)
    (hI : Runs Δ' B fIntroTable [toVal (k + 1), toVal v, toVal N, toVal T] (toVal R) CI)
    (hC : 100 + Cc + Cbag + Cnb + CI ≤ C) :
    Runs Δ' B fTables [toVal x, toVal k, toVal (NT.intro v c)] (toVal R) C := by
  refine Runs.mk (hΔ.e4 _ _ Δ_tables) ?_
  simp only [toVal_nt_intro]
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
     apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
     rfl; rfl; simp; apply EvLe.letE; apply Runs.evle ?hargs28167_17 ?hrun28167_17;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply Runs.evle ?hargs28167_31 ?hrun28167_31; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.add); (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLe.lit);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply Runs.evle ?hargs28167_41 ?hrun28167_41);
     (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
     (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
     (on_goal 15 => apply EvLe.snd); (on_goal 15 => apply EvLe.var);
     (on_goal 18 => apply EvLL.cons);
     (on_goal 18 => apply Runs.evle ?hargs28167_49 ?hrun28167_49);
     (on_goal 22 => apply EvLL.cons); (on_goal 20 => apply EvLe.snd);
     (on_goal 20 => apply EvLe.snd); (on_goal 20 => apply EvLe.var);
     (on_goal 23 => exact EvLL.nil); (on_goal 20 => rfl); (on_goal 20 => assumption);
     (on_goal 18 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => rfl);
     (on_goal 14 => assumption); (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem join_assemble (x : List ℕ) (k : ℕ) (a b : NT) (Ta Tb : List CT) (R : List CT) (Ca Cb CJ C : ℕ)
    (hB : 500 < B) (hk : k + 1 < B)
    (IHa : Runs Δ' B fTables [toVal x, toVal k, toVal a] (toVal Ta) Ca)
    (IHb : Runs Δ' B fTables [toVal x, toVal k, toVal b] (toVal Tb) Cb)
    (hJ : Runs Δ' B fJoinTable [toVal (k + 1), toVal Ta, toVal Tb] (toVal R) CJ)
    (hC : 100 + Ca + Cb + CJ ≤ C) :
    Runs Δ' B fTables [toVal x, toVal k, toVal (NT.join a b)] (toVal R) C := by
  refine Runs.mk (hΔ.e4 _ _ Δ_tables) ?_
  simp only [toVal_nt_join]
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
     apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
     rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
     (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl;
     apply Runs.evle ?hargs28765_26 ?hrun28765_26; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.add); (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLe.lit);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply Runs.evle ?hargs28765_32 ?hrun28765_32);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => apply EvLL.cons); (on_goal 13 => apply EvLe.fst);
     (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.var);
     (on_goal 16 => exact EvLL.nil); (on_goal 11 => rfl); (on_goal 11 => rfl);
     (on_goal 11 => rfl); (on_goal 11 => assumption); (on_goal 9 => apply EvLL.cons);
     (on_goal 9 => apply Runs.evle ?hargs28765_47 ?hrun28765_47); (on_goal 13 => apply EvLL.cons);
     (on_goal 11 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
     (on_goal 13 => apply EvLe.snd); (on_goal 13 => apply EvLe.snd);
     (on_goal 13 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 11 => rfl);
     (on_goal 11 => rfl); (on_goal 11 => rfl); (on_goal 11 => assumption);
     (on_goal 9 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

end asm

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Tables` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# `tables` as an F-function (recursion over the nice tree), with the closed-form cost

`tables_runs`: for a good nice tree of width `≤ k + 1` whose size / labels are `≤ M`, on a graph word of length `≤ M`,
the function `fTables` computes `tables (adjOfWord x) k nt` within `nt.size · cnode M k` steps, where
`cnode M k = (M+1)^15 · 2^(4000 (k+2)^3)`.
-/

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

theorem Y_ge (k : ℕ) : 8 ≤ (k + 2) ^ 3 := by
  have : 2 ^ 3 ≤ (k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simpa using this

theorem X_le_Y (k : ℕ) : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _

theorem cnode_ge (M k : ℕ) : 1000 ≤ cnode M k := by
  unfold cnode
  have h1 := Q_ge M
  have hY := Y_ge k
  have h2 : 1000 ≤ 2 ^ (4000 * (k + 2) ^ 3) :=
    le_trans (by norm_num : 1000 ≤ 2 ^ 10) (pw_le (by omega))
  calc 1000 ≤ 2 ^ (4000 * (k + 2) ^ 3) := h2
    _ ≤ (M + 1) ^ 15 * 2 ^ (4000 * (k + 2) ^ 3) := Nat.le_mul_of_pos_left _ h1

theorem mx_intro_le (v : ℕ) (c : NT) : mx c ≤ mx (NT.intro v c) := by
  simp only [mx, toVal_nt_intro, Val.maxNat]; omega

theorem mx_forget_le (v : ℕ) (c : NT) : mx c ≤ mx (NT.forget v c) := by
  simp only [mx, toVal_nt_forget, Val.maxNat]; omega

theorem mx_join_left_le (a b : NT) : mx a ≤ mx (NT.join a b) := by
  simp only [mx, toVal_nt_join, Val.maxNat]; omega

theorem mx_join_right_le (a b : NT) : mx b ≤ mx (NT.join a b) := by
  simp only [mx, toVal_nt_join, Val.maxNat]; omega

/-! ### isolated numerics -/

theorem b500_of {B C S : ℕ} (hC : 1000 ≤ C) (hS : 1 ≤ S) (hB : (S * C + 2) ^ 2 < B) : 500 < B := by
  have h1 : 1000 ≤ S * C := le_trans hC (Nat.le_mul_of_pos_left _ hS)
  have h2 : (1000 + 2) ^ 2 ≤ (S * C + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem sq_size_mono {B a b C : ℕ} (h : a ≤ b) (hB : (b * C + 2) ^ 2 < B) : (a * C + 2) ^ 2 < B :=
  sq_lt_of_le (Nat.mul_le_mul_right _ h) hB

theorem sq_cost_le {B c C S : ℕ} (hc : c ≤ C) (hS : 1 ≤ S) (hB : (S * C + 2) ^ 2 < B) : (c + 2) ^ 2 < B :=
  sq_lt_of_le (le_trans hc (Nat.le_mul_of_pos_left _ hS)) hB

theorem cost_forget (s C F : ℕ) (h : 200 + F ≤ C) : 60 + s * C + F ≤ (s + 1) * C := by
  have : (s + 1) * C = s * C + C := by ring
  omega

theorem cost_join (a b C F : ℕ) (h : 200 + F ≤ C) : 100 + a * C + b * C + F ≤ (a + b + 1) * C := by
  have : (a + b + 1) * C = a * C + b * C + C := by ring
  omega

theorem cost_intro (s C Cbag Cnb CI M X : ℕ) (h : 200 + 60 * M ^ 2 + X * (28 * M + 120) + CI ≤ C)
    (hbag : Cbag ≤ 60 * M ^ 2) (hnb : Cnb ≤ X * (28 * M + 120) + 60) :
    100 + s * C + Cbag + Cnb + CI ≤ (s + 1) * C := by
  have : (s + 1) * C = s * C + C := by ring
  omega

theorem sz_sq_le {s M : ℕ} (h : s ≤ M) : 60 * s ^ 2 ≤ 60 * M ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

theorem nbrs_cost_le {c X L M : ℕ} (hc : c ≤ X) (hL : L ≤ M) : c * (28 * L + 120) + 60 ≤ X * (28 * M + 120) + 60 := by
  have := Nat.mul_le_mul hc (show 28 * L + 120 ≤ 28 * M + 120 by omega)
  omega

section tables

variable {Δ' : ℕ → Option Tm} (hΔ : Ext4 Δ') (B : ℕ)

include hΔ

theorem tables_runs (x : List ℕ) (k M : ℕ) (hxM : x.length ≤ M) (hn : (nOfWord x) ^ 2 < B) (hk : k + 2 < B) :
    ∀ nt : NT, nt.Good (adjOfWord x) → nt.toRT.Width (k + 1) → sz nt ≤ M → mx nt ≤ M →
      (nt.size * cnode M k + 2) ^ 2 < B →
      Runs Δ' B fTables [toVal x, toVal k, toVal nt] (toVal (tables (adjOfWord x) k nt))
        (nt.size * cnode M k) := by
  intro nt
  induction nt with
  | leaf =>
    intro hg hw hs hm hB
    have hc := cnode_ge M k
    have hsz : NT.size NT.leaf = 1 := rfl
    rw [hsz] at hB ⊢
    have hB500 : 500 < B := b500_of hc le_rfl hB
    have e : toVal (tables (adjOfWord x) k NT.leaf) =
        Val.cons (Val.cons (.nat 0) (.cons (.cons (.nat 0) (.nat 0)) (.nat 0))) (.nat 0) := by
      simp only [tables, CT.start, toVal_cons, toVal_ct, toVal_empty_finset, toVal_nil, toVal_nat]
    rw [e]
    refine Runs.mk (hΔ.e4 _ _ Δ_tables) ?_
    simp only [toVal_nt_leaf]
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
       apply EvLe.cons; apply EvLe.lit; (on_goal 3 => apply EvLe.cons);
       (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
       (on_goal 5 => apply EvLe.lit); (on_goal 7 => apply EvLe.lit);
       (on_goal 9 => apply EvLe.lit); omega; rfl; omega; rfl; omega; rfl; omega; rfl; omega;
       rfl)
    · omega
  | forget y c ih =>
    intro hg hw hs hm hB
    have hgc : c.Good (adjOfWord x) := hg.2
    have hwc : c.toRT.Width (k + 1) := NT.width_forget hw
    have hsc : sz c ≤ M := by have := sz_nt_forget y c; omega
    have hmc : mx c ≤ M := le_trans (mx_forget_le y c) hm
    have hcn := cnode_ge M k
    have hsize : (NT.forget y c).size = c.size + 1 := rfl
    have hB500 : 500 < B := b500_of hcn (by omega) hB
    have hB' := hB
    rw [hsize] at hB'
    have hBc : (c.size * cnode M k + 2) ^ 2 < B := sq_size_mono (Nat.le_succ _) hB'
    have hfn : 200 + forgetCostF (128 * (k + 2) ^ 3) (2 ^ (96 * (k + 2) ^ 3)) ≤ cnode M k :=
      forget_node' ((k + 2) ^ 3) M (Y_ge k)
    have IH := ih hgc hwc hsc hmc hBc
    have hF := forgetTable_runs hΔ B y (tables (adjOfWord x) k c) (128 * (k + 2) ^ 3) (2 ^ (96 * (k + 2) ^ 3))
      (tables_sz_le hgc hwc) (tables_length_le_pow hgc hwc)
      (sq_cost_le (S := (NT.forget y c).size) (by omega) (by rw [hsize]; omega) hB)
    have e : tables (adjOfWord x) k (NT.forget y c) = forgetTable y (tables (adjOfWord x) k c) := rfl
    rw [e]
    refine forget_assemble hΔ B x k y c _ _ _ _ _ hB500 IH hF ?_
    rw [hsize]
    exact cost_forget _ _ _ hfn
  | join a b iha ihb =>
    intro hg hw hs hm hB
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good (adjOfWord x) a ∧ NT.Good (adjOfWord x) b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adjOfWord x u v = true ∨ adjOfWord x v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hwa : a.toRT.Width (k + 1) := NT.width_join_left hw
    have hwb : b.toRT.Width (k + 1) := NT.width_join_right hw
    have hsab := sz_nt_join a b
    have hsa : sz a ≤ M := by omega
    have hsb : sz b ≤ M := by omega
    have hma : mx a ≤ M := le_trans (mx_join_left_le a b) hm
    have hmb : mx b ≤ M := le_trans (mx_join_right_le a b) hm
    have hcn := cnode_ge M k
    have hsize : (NT.join a b).size = a.size + b.size + 1 := rfl
    have hB500 : 500 < B := b500_of hcn (by omega) hB
    have hB' := hB
    rw [hsize] at hB'
    have hBa : (a.size * cnode M k + 2) ^ 2 < B := sq_size_mono (by omega) hB'
    have hBb : (b.size * cnode M k + 2) ^ 2 < B := sq_size_mono (by omega) hB'
    have IHa := iha hga hwa hsa hma hBa
    have IHb := ihb hgb hwb hsb hmb hBb
    have hjn : 200 + joinCostF (14000 * (128 * (k + 2) ^ 3 + 1) * 2 ^ (1296 * (k + 2) ^ 3))
        (2 ^ (96 * (k + 2) ^ 3)) (2 ^ (96 * (k + 2) ^ 3)) (2 ^ (432 * (k + 2) ^ 3)) (128 * (k + 2) ^ 3) ≤
        cnode M k := join_node' ((k + 2) ^ 3) M (Y_ge k)
    have hcard : a.bag.card ≤ k + 2 := bag_card_le_of_width hwa
    have hs3 : a.bag.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
    have hs33 : (a.bag.card + (k + 1) + 2) ^ 3 ≤ 27 * (k + 2) ^ 3 := by
      calc (a.bag.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left hs3 3
        _ = 27 * (k + 2) ^ 3 := by ring
    have hCj : 14000 * (128 * (k + 2) ^ 3 + 1) * 2 ^ (48 * (a.bag.card + (k + 1) + 2) ^ 3) ≤
        14000 * (128 * (k + 2) ^ 3 + 1) * 2 ^ (1296 * (k + 2) ^ 3) :=
      Nat.mul_le_mul_left _ (pw_le (by omega))
    have hwfa : ∀ c ∈ tables (adjOfWord x) k a, c.Wf a.bag (k + 1) := fun c hc => tables_wf hga c hc
    have hwfb : ∀ c ∈ tables (adjOfWord x) k b, c.Wf a.bag (k + 1) := fun c hc => by
      rw [hab]; exact tables_wf hgb c hc
    have hmem : ∀ e, e ∈ (tables (adjOfWord x) k a).flatMap
        (fun ca => (tables (adjOfWord x) k b).flatMap (fun cb => joinC (k + 1) ca cb)) →
        e ∈ tables (adjOfWord x) k (NT.join a b) := by
      intro e he
      show e ∈ joinTable (k + 1) (tables (adjOfWord x) k a) (tables (adjOfWord x) k b)
      simp only [joinTable, List.mem_dedup]
      exact he
    have hJ := joinTable_runs hΔ B (k + 1) a.bag (tables (adjOfWord x) k a) (tables (adjOfWord x) k b)
      (128 * (k + 2) ^ 3) (14000 * (128 * (k + 2) ^ 3 + 1) * 2 ^ (1296 * (k + 2) ^ 3))
      (2 ^ (96 * (k + 2) ^ 3)) (2 ^ (96 * (k + 2) ^ 3)) (2 ^ (432 * (k + 2) ^ 3)) (128 * (k + 2) ^ 3)
      hwfa hwfb (tables_sz_le hga hwa) (tables_sz_le hgb hwb) hCj
      (fun a' ha' b' hb' => joinC_length_le_k hcard (hwfa a' ha') (hwfb b' hb'))
      (tables_length_le_pow hga hwa) (tables_length_le_pow hgb hwb) Nat.one_le_two_pow Nat.one_le_two_pow
      (fun e he => tables_sz_le hg hw e (hmem e he))
      (sq_cost_le (S := (NT.join a b).size) (by omega) (by rw [hsize]; omega) hB)
    have e : tables (adjOfWord x) k (NT.join a b) =
        joinTable (k + 1) (tables (adjOfWord x) k a) (tables (adjOfWord x) k b) := rfl
    rw [e]
    have hk1 : k + 1 < B := by omega
    refine join_assemble hΔ B x k a b _ _ _ _ _ _ _ hB500 hk1 IHa IHb hJ ?_
    rw [hsize]
    exact cost_join _ _ _ _ hjn
  | intro v c ih =>
    intro hg hw hs hm hB
    have hgfull := hg
    obtain ⟨hvB, -, -, hgc⟩ := hg
    have hwc : c.toRT.Width (k + 1) := NT.width_intro hw
    have hsc : sz c ≤ M := by have := sz_nt_intro v c; omega
    have hmc : mx c ≤ M := le_trans (mx_intro_le v c) hm
    have hvM : v ≤ M := le_trans (le_mx_nt (NT.intro v c) (by simp [NT.mentioned])) hm
    have hbagM : ∀ u ∈ c.bag, u ≤ M := fun u hu => le_trans (le_mx_nt c (bag_subset_mentioned c hu)) hmc
    have hcn := cnode_ge M k
    have hsize : (NT.intro v c).size = c.size + 1 := rfl
    have hB500 : 500 < B := b500_of hcn (by omega) hB
    have hB' := hB
    rw [hsize] at hB'
    have hBc : (c.size * cnode M k + 2) ^ 2 < B := sq_size_mono (Nat.le_succ _) hB'
    have IH := ih hgc hwc hsc hmc hBc
    have hin : 200 + 60 * M ^ 2 + (k + 2) * (28 * M + 120) +
        introCostF (10 ^ 16 * (128 * (k + 2) ^ 3 + M + 1) ^ 15 * 2 ^ (3456 * (k + 2) ^ 3))
          (2 ^ (1728 * (k + 2) ^ 3)) (2 ^ (96 * (k + 2) ^ 3)) (128 * (k + 2) ^ 3) (2 ^ (1824 * (k + 2) ^ 3)) ≤
        cnode M k := intro_node' ((k + 2) ^ 3) M (k + 2) (Y_ge k) (X_le_Y k)
    have hcard : c.bag.card ≤ k + 2 := bag_card_le_of_width hwc
    have hs3 : c.bag.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
    have hs33 : (c.bag.card + (k + 1) + 2) ^ 3 ≤ 27 * (k + 2) ^ 3 := by
      calc (c.bag.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left hs3 3
        _ = 27 * (k + 2) ^ 3 := by ring
    have hCi : E3C.introCCost (128 * (k + 2) ^ 3 + M + 1) (c.bag.card + (k + 1) + 2) ≤
        10 ^ 16 * (128 * (k + 2) ^ 3 + M + 1) ^ 15 * 2 ^ (3456 * (k + 2) ^ 3) := by
      unfold E3C.introCCost
      exact Nat.mul_le_mul_left _ (pw_le (by omega))
    have hwf : ∀ t ∈ tables (adjOfWord x) k c, t.Wf c.bag (k + 1) := fun t ht => tables_wf hgc t ht
    have hYk := X_le_Y k
    have hmem : ∀ e, e ∈ (tables (adjOfWord x) k c).flatMap (introC (k + 1) v (nbrs (adjOfWord x) v c.bag)) →
        e ∈ tables (adjOfWord x) k (NT.intro v c) := by
      intro e he
      show e ∈ introTable (k + 1) v (nbrs (adjOfWord x) v c.bag) (tables (adjOfWord x) k c)
      simp only [introTable, List.mem_dedup]
      exact he
    have hNc : (nbrs (adjOfWord x) v c.bag).card ≤ 128 * (k + 2) ^ 3 + M := by
      have h1 : nbrs (adjOfWord x) v c.bag ⊆ c.bag := Finset.filter_subset _ _
      have := Finset.card_le_card h1
      omega
    have hI := introTable_runs hΔ B (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag (tables (adjOfWord x) k c)
      (128 * (k + 2) ^ 3 + M) (10 ^ 16 * (128 * (k + 2) ^ 3 + M + 1) ^ 15 * 2 ^ (3456 * (k + 2) ^ 3))
      (2 ^ (1728 * (k + 2) ^ 3)) (2 ^ (96 * (k + 2) ^ 3)) (128 * (k + 2) ^ 3) (2 ^ (1824 * (k + 2) ^ 3))
      hwf (fun t ht => le_trans (tables_sz_le hgc hwc t ht) (Nat.le_add_right _ _))
      (fun t ht => mx_ct_le_of_wf (hwf t ht) (fun u hu => le_trans (hbagM u hu) (Nat.le_add_left _ _))
        (by omega))
      (by omega) hNc (by omega) hCi
      (fun t ht => introC_length_le hcard (hwf t ht)) (tables_length_le_pow hgc hwc)
      (fun e he => tables_sz_le hgfull hw e (hmem e he)) (introTable_pre_le hgc hwc _)
      (sq_cost_le (S := (NT.intro v c).size) (by omega) (by rw [hsize]; omega) hB)
    have hbag := ntBag_runs hΔ B hB500 c
    have hnb := nbrs_runs hΔ B x v c.bag hB500 hn
    have e : tables (adjOfWord x) k (NT.intro v c) =
        introTable (k + 1) v (nbrs (adjOfWord x) v c.bag) (tables (adjOfWord x) k c) := rfl
    rw [e]
    have hk1 : k + 1 < B := by omega
    refine intro_assemble hΔ B x k v c _ _ _ _ _ _ _ _ hB500 hk1 IH hbag hnb hI ?_
    rw [hsize]
    exact cost_intro _ _ _ _ _ M (k + 2) hin (sz_sq_le hsc) (nbrs_cost_le hcard hxM)

end tables

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E4

open ToVal Lib1 Lax689794Proofs.Chars Lax689794Proofs.Trees CT

theorem size_le_M {nt : NT} {M : ℕ} (h : sz nt ≤ M) : nt.size ≤ M := by
  have := size_le_sz_nt nt; omega

end E4

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E4Assembly` -/

/-!
# E4: the worked assembly with E1 + E2 + E3 + E4 — `tables` in the union table

`asm4Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`) and
`asm4Δ = layerΔ Lib.Δ 128 asm4Tbl`.  The assembler that also adds E5/E6 takes any table `tbl'` with
`E3.asmTbl ⊑ tbl'` and `e4Tbl ⊑ tbl'` (e.g. `orElseΔ asm4Tbl e5Tbl`) and gets `Ext4 (layerΔ Lib.Δ 128 tbl')` from
`Ext4.of_tbl`; then `E_tables` (and every other E4 theorem) holds in `layerΔ Lib.Δ 128 tbl'`.
-/

/-! ### `Lax689794Proofs.Fun.E6bFind` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

/-!
# `findSome?` with the cost of the *examined prefix* only

`Lib4.findSome_runs` charges every element of the list.  `extract` searches the tables with `findSome?` and each
successful candidate performs a *recursive extraction*, so charging all successful candidates would multiply the
cost by the table length at every level.  Here: `prefixSome f l` is the list of examined elements (up to and including the
first `some`), and `findSome_first_runs` charges `Cn` per non-hit and `Ch` once, for the hit only.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lib1 Lib4

/-- the elements `findSome?` examines: up to and including the first `some` -/
def prefixSome {α β : Type} (f : α → Option β) : List α → List α
  | [] => []
  | a :: l => a :: (match f a with | none => prefixSome f l | some _ => [])

theorem prefixSome_length_le {α β : Type} (f : α → Option β) : ∀ l : List α, (prefixSome f l).length ≤ l.length
  | [] => by simp [prefixSome]
  | a :: l => by
    have := prefixSome_length_le f l
    cases h : f a <;> simp [prefixSome, h] <;> omega

theorem mem_prefixSome {α β : Type} (f : α → Option β) : ∀ {l : List α} {a : α}, a ∈ prefixSome f l → a ∈ l
  | [], a, h => by simp [prefixSome] at h
  | b :: l, a, h => by
    simp only [prefixSome] at h
    cases hb : f b with
    | none =>
      simp only [hb, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_prefixSome f h)
    | some c =>
      simp only [hb, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; simp

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Lib4.Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

/-- the prefix form of `findSome_runs` -/
theorem findSome_pre_runs (fid : ℕ) (ctx : Val) (f : α → Option β) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ prefixSome f l, Runs Δ' B fid [ctx, toVal a] (toVal (f a)) (cf a)) (hB : 1 < B) :
    Runs Δ' B fFindSome [.nat fid, ctx, toVal l] (toVal (l.findSome? f))
      (24 * (prefixSome f l).length + 6 + ((prefixSome f l).map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_findSome) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp [prefixSome]
  | cons a l ih =>
    have h1 := hf a (by simp [prefixSome])
    refine Runs.mk (hΔ _ _ Δ_findSome) ?_
    cases hp : f a with
    | none =>
      have ih := ih (fun x hx => hf x (by simp only [prefixSome, hp]; exact List.mem_cons_of_mem _ hx))
      simp only [hp] at h1
      simp only [List.findSome?_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle_v ?hft46941_7 ?hargs46941_7 ?hrun46941_7;
         (on_goal 7 => apply EvLe.var); (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl;
         rfl; simp; apply Runs.evle ?hargs46941_25 ?hrun46941_25;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [prefixSome, hp, List.length_cons, List.map_cons, List.sum_cons]; omega
    | some b =>
      simp only [hp] at h1
      simp only [List.findSome?_cons, hp]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle_v ?hft47148_7 ?hargs47148_7 ?hrun47148_7;
         (on_goal 7 => apply EvLe.var); (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl;
         rfl; rfl; apply EvLe.var; rfl)
      · simp only [prefixSome, hp, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        omega

end proofs

theorem sum_prefix_le {α β : Type} (f : α → Option β) (cf : α → ℕ) (Cn Ch : ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a = none → cf a ≤ Cn) → (∀ a ∈ l, (f a).isSome → cf a ≤ Ch) →
      ((prefixSome f l).map cf).sum ≤ (prefixSome f l).length * Cn + Ch
  | [], _, _ => by simp [prefixSome]
  | a :: l, hn, hs => by
    have ih := sum_prefix_le f cf Cn Ch l (fun x hx => hn x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    cases hp : f a with
    | none =>
      have h1 := hn a (List.mem_cons_self ..) hp
      simp only [prefixSome, hp, List.length_cons, List.map_cons, List.sum_cons]
      nlinarith
    | some b =>
      have h1 := hs a (List.mem_cons_self ..) (by simp [hp])
      simp only [prefixSome, hp, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega

section proofs2

variable {Δ' : ℕ → Option Tm} (hΔ : Lib4.Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

/-- **`findSome?` with a per-hit cost**: non-hits cost `≤ Cn`, hits `≤ Ch`; only the first hit is charged. -/
theorem findSome_first_runs (fid : ℕ) (ctx : Val) (f : α → Option β) (cf : α → ℕ) (l : List α) (Cn Ch : ℕ)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (f a)) (cf a))
    (hn : ∀ a ∈ l, f a = none → cf a ≤ Cn) (hs : ∀ a ∈ l, (f a).isSome → cf a ≤ Ch) (hB : 1 < B) :
    Runs Δ' B fFindSome [.nat fid, ctx, toVal l] (toVal (l.findSome? f)) (24 * l.length + 6 + l.length * Cn + Ch) := by
  have h := findSome_pre_runs hΔ B fid ctx f cf l (fun a ha => hf a (mem_prefixSome f ha)) hB
  have hsum := sum_prefix_le f cf Cn Ch l hn hs
  have hl := prefixSome_length_le f l
  refine h.mono ?_
  have : (prefixSome f l).length * Cn ≤ l.length * Cn := Nat.mul_le_mul_right _ hl
  omega

end proofs2

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bDefs` -/

section

/-!
# the table `e6bTbl` (ids `704 … 767`) — `extract`

`extract adj k nt target` (`Chars/Alg.lean`) searches with `findSome?`; here it is the recursive F-function `fExtract`.

| id | function | arguments |
|---|---|---|
| 704 `fExtract` | `extract (adjOfWord x) k nt target` (an `Option RT`) | `[x, k, nt, target]` |
| 705 `fFgCand` | forget candidate `cq ↦ if forgetC y cq = target then extract c cq else none` | `[(x,k,y,c,target), cq]` |
| 706 `fInCand` | introduce candidate (`realIntro` after a successful recursive extraction) | `[((k+1,v,N),x,k,c,bag,target), cq]` |
| 707 `fJnOuter` | join outer candidate `ca ↦ Tb.findSome? (inner ca)` | `[((x,k,a,b,bag,target), Tb), ca]` |
| 708 `fJnInner` | join inner candidate | `[(ca,x,k,a,b,bag,target), cb]` |
| 709 `fExtractUn` | packed `fExtract` | `[(x, k, nt, target)]` |
| 710 `fExtractFirst` | `match tables … with [] => none | c :: _ => extract … c` (the extraction step of `improveC`) | `[x, k, nt]` |

The tables are computed once per node (`fTables`, E4); `bag`, `nbrs` once per node; the candidates run over the table.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open Lib1

theorem Δ_extract : e6bΔ fExtract = some extractTm := by
  simp [e6bΔ, layerΔ_ge e6bTbl (show 128 ≤ fExtract by decide)]; rfl

theorem Δ_fgCand : e6bΔ fFgCand = some fgCandTm := by
  simp [e6bΔ, layerΔ_ge e6bTbl (show 128 ≤ fFgCand by decide)]; rfl

theorem Δ_inCand : e6bΔ fInCand = some inCandTm := by
  simp [e6bΔ, layerΔ_ge e6bTbl (show 128 ≤ fInCand by decide)]; rfl

theorem Δ_jnOuter : e6bΔ fJnOuter = some jnOuterTm := by
  simp [e6bΔ, layerΔ_ge e6bTbl (show 128 ≤ fJnOuter by decide)]; rfl

theorem Δ_jnInner : e6bΔ fJnInner = some jnInnerTm := by
  simp [e6bΔ, layerΔ_ge e6bTbl (show 128 ≤ fJnInner by decide)]; rfl

theorem Δ_extractFirst : e6bΔ fExtractFirst = some extractFirstTm := by
  simp [e6bΔ, layerΔ_ge e6bTbl (show 128 ≤ fExtractFirst by decide)]; rfl

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMerge` -/

/-!
# `realJoin` with the target-sequence length as a separate parameter

**Why this file exists.**  the original (unprimed, now removed) `mergeAR_runs` of `E5D` bounded the cost of one `findPath` call by `fpBound s L`, which contains
`3^(2(L+L)+1+s)`: the length `lw` of the *target run sequence* is bounded by the global size bound `s` (`findPathCost_le`,
hypothesis `lw ≤ s`).  For `realJoin` on the trees built by `extract`, `s` must dominate the size of the *real trees*, which
grows with `|nt|`, so that bound is exponential in `|nt|`.  The run sequences of a characteristic of a boundary of `b` vertices
have length `≤ 2 kmax + 1` (`RB`), a bound independent of the tree.  Here: `fpBound'` with `3^(2(L+L)+1+Ly)`, and the
three statements `mergeAR_runs'`, `mergeKids_runs'`, `mergeReal_runs'`, `realJoin_runs'` re-proved with the extra
hypothesis `RB · Ly` on the target (proofs identical to `E5D`'s; only the `findPath` cost lemma differs).
-/

/-! ### `Lax689794Proofs.Fun.E6bMath1` -/

/-!
# mathematics of the extraction cost analysis, part 1

* `char_wf` : the characteristic of a connected real tree covering the boundary is a well-formed characteristic
  (`Wf B (w+1)`) when the tree has width `w`.  (`extract` calls `realIntro`/`realJoin` on `t.char B` for the *real* trees
  it built, not on table entries, so the size bounds of the tables do not apply to them directly.)
-/

/-! ### `Lax689794Proofs.Fun.E6bMath2` -/

/-!
# mathematics of the extraction cost analysis, part 2

Run sequences of the *un-normalised* results of `introPlans` (the inputs of `norm` and `domCB` in `realIntro`) have entries
`≤ maxEntry t + 1` (a region gets the new vertex) or `≤ b + 1` (a new branch: `M ∪ {v}`), so their run sequences have length
`≤ 2 K + 1`, and the plans themselves have size polynomial in `count t` and `b`.
-/

/-! ### sizes of the plans -/

/-! ### `Lax689794Proofs.Fun.E6bZ` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the `Z`-calculus

`x ≤ Z^p` bounds: monotone in `p`, closed under `*` (exponents add), `+` (exponent `+1`), `+1`, powers, and multiplication by a
numeral `c ≤ Z`.  Used to bound the polynomial cost functions of E2/E3/E5 (whose arguments are all `≤ Z^p` for the common
ceiling `Z = Zc M k`).
-/

namespace Lax689794Proofs.Fun

namespace E6b

section zcalc

variable {Z : ℕ}

theorem zb_mono {x p q : ℕ} (h : x ≤ Z ^ p) (hpq : p ≤ q) (hZ : 1 ≤ Z) : x ≤ Z ^ q :=
  le_trans h (Nat.pow_le_pow_right hZ hpq)

theorem zb_mul {x y p q : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ q) : x * y ≤ Z ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul h1 h2

theorem zb_add {x y p r : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ p) (hZ : 2 ≤ Z) (hpr : p + 1 ≤ r) : x + y ≤ Z ^ r := by
  have h3 : Z ^ p + Z ^ p ≤ Z ^ (p + 1) := by
    rw [pow_succ]
    have : 1 ≤ Z ^ p := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact le_trans (by omega) (le_trans h3 (Nat.pow_le_pow_right (by omega) hpr))

theorem zb_add' {x y p q r : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ q) (hZ : 2 ≤ Z) (hp : p ≤ r) (hq : q ≤ r) :
    x + y ≤ Z ^ (r + 1) :=
  zb_add (zb_mono h1 hp (by omega)) (zb_mono h2 hq (by omega)) hZ le_rfl

/-- a sum: exponent `max + 1` (no bookkeeping needed at the call site) -/
theorem zb_addm {x y p q : ℕ} (h1 : x ≤ Z ^ p) (h2 : y ≤ Z ^ q) (hZ : 2 ≤ Z) : x + y ≤ Z ^ (max p q + 1) :=
  zb_add' h1 h2 hZ (le_max_left p q) (le_max_right p q)

theorem zb_succ {x p : ℕ} (h : x ≤ Z ^ p) (hZ : 2 ≤ Z) : x + 1 ≤ Z ^ (p + 1) :=
  zb_add (zb_mono h le_rfl (by omega)) (by
    have : 1 ≤ Z ^ p := Nat.one_le_pow _ _ (by omega)
    omega) hZ le_rfl

theorem zb_pow {x p : ℕ} (h : x ≤ Z ^ p) (n : ℕ) : x ^ n ≤ Z ^ (p * n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h n

theorem zb_num {c : ℕ} (hc : c ≤ Z) : c ≤ Z ^ 1 := by simpa using hc

theorem zb_cmul {c x p : ℕ} (hc : c ≤ Z) (h : x ≤ Z ^ p) : c * x ≤ Z ^ (1 + p) := by
  have := zb_mul (zb_num hc) h
  simpa [add_comm] using this

theorem cnum {c : ℕ} (hc : c ≤ 2 ^ 200) (hZ : 2 ^ 200 ≤ Z) : c ≤ Z := le_trans hc hZ

/-! ### the cost functions of E2, E5 -/

variable (hZ : 2 ^ 200 ≤ Z)

include hZ

theorem hZ2 : 2 ≤ Z := le_trans (by norm_num) hZ

theorem hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ

end zcalc

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bNum` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the arithmetic of the cost bounds

`Yk k = (k+2)^3`, `Zc M k = (M+1) · 2^(1728 Yk k)`: a *common ceiling*.  Every quantity of the cost analysis is at most
a power of `Zc M k`: `M+1 ≤ Zc`, `2^(1728 Y) ≤ Zc`, `k+2 ≤ Y ≤ 2^Y`, constants `≤ 2^Y` (as `Y ≥ 8`).  The cost functions of
E2/E3/E5 are polynomials in the sizes, so bounding all their arguments by `Zc^a` bounds them by `C · Zc^d`.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open E5R E5D

theorem Yk_ge (k : ℕ) : 8 ≤ Yk k := E4.Y_ge k

theorem lin_Yk (k : ℕ) : k + 2 ≤ Yk k := E4.X_le_Y k

theorem Zc_ge_M (M k : ℕ) : M + 1 ≤ Zc M k := by
  unfold Zc
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem Zc_ge_pow (M k : ℕ) : 2 ^ (1728 * Yk k) ≤ Zc M k := by
  unfold Zc
  exact Nat.le_mul_of_pos_left _ (by omega)

/-! ## the parameters of the `realIntro` call -/

/-- bound on the sizes of everything `realIntro` is applied to (trees, plans, characteristics) -/
def sI (M k : ℕ) : ℕ := 16000 * Yk k * (M + 1)

/-- bound on the run-sequence length of the results of `introPlans`: `2 (k+3) + 1` -/
def LrI (k : ℕ) : ℕ := 2 * k + 7

/-- bound on every natural number of the input of `introPlans` -/
def UI (M k : ℕ) : ℕ := M + 128 * Yk k + k + 2

/-! ### the basic bounds by powers of `Zc` -/

theorem Zc_big (M k : ℕ) : 2 ^ 200 ≤ Zc M k :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by have := Yk_ge k; omega)) (Zc_ge_pow M k)

theorem b_pow (M k e j : ℕ) (he : e ≤ 1728 * Yk k * j) : 2 ^ e ≤ Zc M k ^ j := by
  calc 2 ^ e ≤ 2 ^ (1728 * Yk k * j) := Nat.pow_le_pow_right (by norm_num) he
    _ = (2 ^ (1728 * Yk k)) ^ j := by rw [pow_mul]
    _ ≤ Zc M k ^ j := Nat.pow_le_pow_left (Zc_ge_pow M k) j

theorem b_M (M k : ℕ) : M + 1 ≤ Zc M k ^ 1 := by simpa using Zc_ge_M M k

theorem b_Y (M k : ℕ) : Yk k ≤ Zc M k ^ 1 := by
  have h1 : Yk k < 2 ^ Yk k := Nat.lt_two_pow_self
  have h2 := b_pow M k (Yk k) 1 (by have := Yk_ge k; omega)
  omega

theorem b_k (M k : ℕ) : k + 2 ≤ Zc M k ^ 1 := le_trans (lin_Yk k) (b_Y M k)

theorem b_UI (M k : ℕ) : UI M k + 1 ≤ Zc M k ^ 1 := by
  unfold UI
  have h1 : Yk k < 2 ^ Yk k := Nat.lt_two_pow_self
  have hk := lin_Yk k
  have h2 : 128 * Yk k + k + 3 ≤ 2 ^ (1728 * Yk k) := by
    have h3 : 130 * Yk k ≤ 2 ^ 8 * 2 ^ Yk k := Nat.mul_le_mul (by norm_num) (le_of_lt h1)
    have h4 : 2 ^ 8 * 2 ^ Yk k = 2 ^ (8 + Yk k) := by rw [pow_add]
    have h5 : 2 ^ (8 + Yk k) ≤ 2 ^ (1728 * Yk k) := Nat.pow_le_pow_right (by norm_num) (by have := Yk_ge k; omega)
    omega
  have h6 : M + 128 * Yk k + k + 2 + 1 ≤ (M + 1) * (128 * Yk k + k + 3) := by nlinarith
  have := Nat.mul_le_mul_left (M + 1) h2
  unfold Zc
  simp only [pow_one]
  nlinarith

theorem introCCost_z (M k : ℕ) : E3C.introCCost (UI M k + 1) (3 * (k + 2)) ≤ Zc M k ^ 18 := by
  unfold E3C.introCCost
  have hZ := Zc_big M k
  have h1 := zb_mul (zb_num (cnum (by norm_num : 10 ^ 16 ≤ 2 ^ 200) hZ)) (zb_pow (b_UI M k) 15)
  have h2 : 2 ^ (128 * (3 * (k + 2)) ^ 3) ≤ Zc M k ^ 2 := b_pow M k _ 2 (by unfold Yk; nlinarith)
  have := zb_mul h1 h2
  exact zb_mono this (by omega) (hZ1 hZ)

/-! ## the parameters of the `realJoin` call -/

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bRealI` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

/-!
# `realIntro` on the trees built by `extract`

`realIntro_at`: the F-function `E5R.fRealIntro` computes `realIntro (k+1) v N Bs t0 target` within `Zc^pRI` steps, where
`t0` is a real decomposition returned by the extraction of the child (`PTD adj c k t0`), `Bs = c.bag`.

What is used from the math layer: `PTD adj c k t0` (so `t0.char Bs` is a well-formed characteristic, `char_wf`),
`tables_wf` (the target is well formed), the P1 bounds (`Wf.vsz_le`, `introPlans_length_le`, `introPlans_vsz_le`), the
plan-size and entry bounds of `E6bMath2`, and `ir_aux` (goodness of the un-normalised results, hence of their `norm`).
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT E5R

/-! ### numerical facts about `k` -/

theorem introCCost_mono {W s s' : ℕ} (h : s ≤ s') : E3C.introCCost W s ≤ E3C.introCCost W s' := by
  unfold E3C.introCCost
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)))

/-! ### the `ExtIP` instance -/

/-! ### the main statement -/

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bRealJ` -/

/-!
# `realJoin` on the trees built by `extract`

`realJoin_at`: `E5D.fRealJoin` computes `realJoin (k+1) a.bag ta tb target` within `Zc^pRJ` steps, where `ta`, `tb` are
real decompositions returned by the extractions of the two children (`PTD`), by `E5D.realJoin_runs'` (the version of
`E5D.realJoin_runs` with the target-sequence length `Ly` as a separate parameter, `E6bMerge`).
-/

/-! ### `Lax689794Proofs.Fun.E6bCand` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

/-!
# the candidate functions of the searches

Each candidate function (`fFgCand`, `fInCand`, `fJnInner`) is run on one table entry.  *Miss*: the branch condition fails
(cost independent of the recursion, value `none`).  *Hit*: the condition holds; the recursive extraction(s) run (their cost is
a hypothesis) and, for introduce/join, the `realIntro`/`realJoin` call (`E6bRealI`, `E6bRealJ`).
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord)

/-- cost of a forget candidate (without the recursion) -/
def cFgC (k : ℕ) : ℕ := 7000 * (128 * Yk k + 1) ^ 5 + 30 * (128 * Yk k) + 200

section fg

variable {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ)

include hΔ

theorem fgCand_miss (x : List ℕ) (k y : ℕ) (c : NT) (target cq : CT) (hcq : sz cq ≤ 128 * Yk k)
    (htg : sz target ≤ 128 * Yk k) (hne : CT.forgetC y cq ≠ target) (hB : (cFgC k + 2) ^ 2 < B) :
    Runs Δ' B fFgCand [toVal (x, k, y, c, target), toVal cq] (toVal (none : Option RT)) (cFgC k) := by
  have hpos : 1 ≤ (128 * Yk k + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hB500 : 500 < B := by
    have : 200 ≤ cFgC k := by unfold cFgC; omega
    nlinarith
  have h1 := E2.forgetC_runs_fits hΔ.e4.e2 hΔ.e4.e1 B y cq (128 * Yk k) hcq
    (lt_of_le_of_lt (Nat.pow_le_pow_left (by unfold cFgC; omega) 2) hB)
  have hd : decide (CT.forgetC y cq = target) = false := by simp [hne]
  have h2 := eqV_runs_typed hΔ.e4.l1 B (by omega) (CT.forgetC y cq) target (decide (CT.forgetC y cq = target))
    (by simp)
  rw [hd] at h2
  have hm : 30 * min (sz (CT.forgetC y cq)) (sz target) ≤ 30 * (128 * Yk k) := by
    have := Nat.min_le_right (sz (CT.forgetC y cq)) (sz target); omega
  have hE2 : E2.fForgetC < B := by show 169 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_fgCand) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.iteF; apply Runs.evle ?hargs137725_1 ?hrun137725_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply Runs.evle ?hargs137725_3 ?hrun137725_3); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
     (on_goal 10 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
  · unfold cFgC; omega

theorem fgCand_hit (x : List ℕ) (k y : ℕ) (c : NT) (cq : CT) (hcq : sz cq ≤ 128 * Yk k)
    (E : ℕ) (hE : Runs Δ' B fExtract [toVal x, toVal k, toVal c, toVal cq]
      (toVal (extract (adjOfWord x) k c cq)) E) (hB : (cFgC k + E + 2) ^ 2 < B) :
    Runs Δ' B fFgCand [toVal (x, k, y, c, CT.forgetC y cq), toVal cq]
      (toVal (extract (adjOfWord x) k c cq)) (cFgC k + E) := by
  have hpos : 1 ≤ (128 * Yk k + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hB500 : 500 < B := by
    have : 200 ≤ cFgC k := by unfold cFgC; omega
    have h2 : (200 + 2) ^ 2 ≤ (cFgC k + E + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have htg : sz (CT.forgetC y cq) ≤ 128 * Yk k := le_trans (E4.sz_forgetC_le y cq) hcq
  have h1 := E2.forgetC_runs_fits hΔ.e4.e2 hΔ.e4.e1 B y cq (128 * Yk k) hcq
    (lt_of_le_of_lt (Nat.pow_le_pow_left (by unfold cFgC; omega) 2) hB)
  have hd : decide (CT.forgetC y cq = CT.forgetC y cq) = true := by simp
  have h2 := eqV_runs_typed hΔ.e4.l1 B (by omega) (CT.forgetC y cq) (CT.forgetC y cq)
    (decide (CT.forgetC y cq = CT.forgetC y cq)) (by simp)
  rw [hd] at h2
  have hm : 30 * min (sz (CT.forgetC y cq)) (sz (CT.forgetC y cq)) ≤ 30 * (128 * Yk k) := by
    have := Nat.min_le_right (sz (CT.forgetC y cq)) (sz (CT.forgetC y cq)); omega
  have hE2 : E2.fForgetC < B := by show 169 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_fgCand) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.iteT; apply Runs.evle ?hargs139189_1 ?hrun139189_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply Runs.evle ?hargs139189_3 ?hrun139189_3); (on_goal 7 => apply EvLL.cons);
     (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
     (on_goal 10 => exact EvLL.nil); (on_goal 5 => rfl); (on_goal 5 => rfl);
     (on_goal 5 => assumption); (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => assumption); simp; apply Runs.evle ?hargs139189_25 ?hrun139189_25;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.snd);
     (on_goal 4 => apply EvLe.var); (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
     (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.snd);
     (on_goal 7 => apply EvLe.var); (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply EvLe.var); (on_goal 13 => exact EvLL.nil); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · unfold cFgC; omega

theorem fgCand_hit' (x : List ℕ) (k y : ℕ) (c : NT) (cq target : CT) (hcq : sz cq ≤ 128 * Yk k)
    (heq : CT.forgetC y cq = target)
    (E : ℕ) (hE : Runs Δ' B fExtract [toVal x, toVal k, toVal c, toVal cq]
      (toVal (extract (adjOfWord x) k c cq)) E) (hB : (cFgC k + E + 2) ^ 2 < B) :
    Runs Δ' B fFgCand [toVal (x, k, y, c, target), toVal cq]
      (toVal (extract (adjOfWord x) k c cq)) (cFgC k + E) := by
  subst heq
  exact fgCand_hit hΔ B x k y c cq hcq E hE hB

end fg

/-! ## introduce candidates -/

/-- the cost of the `introC` call of an introduce candidate -/
def cIntroCb (M k : ℕ) : ℕ := E3C.introCCost (UI M k + 1) (3 * (k + 2)) + 30

/-- the cost of the membership test of an introduce candidate -/
def cMemI (k : ℕ) : ℕ := (30 * (128 * Yk k) + 24) * (2 ^ (1728 * Yk k) + 1) + 8

/-- cost of an introduce candidate (without the recursion and `realIntro`) -/
def cInC (M k : ℕ) : ℕ := cIntroCb M k + cMemI k + 300

theorem cInC_ge (M k : ℕ) : 300 ≤ cInC M k := by unfold cInC; omega

section intro

variable {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ)

include hΔ

/-- the two subcalls of an introduce candidate -/
theorem inCand_calls (x : List ℕ) (k v M : ℕ) (c : NT) (target cq : CT)
    (hg : (NT.intro v c).Good (adjOfWord x)) (hw : (NT.intro v c).toRT.Width (k + 1))
    (hcq : cq ∈ tables (adjOfWord x) k c) (htg : target ∈ tables (adjOfWord x) k (NT.intro v c))
    (hvM : v ≤ M) (hbagM : ∀ u ∈ c.bag, u ≤ M) (hB : (cInC M k + 2) ^ 2 < B) :
    Runs Δ' B E4.fIntroCb [toVal (k + 1, v, nbrs (adjOfWord x) v c.bag), toVal cq]
      (toVal (introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq)) (cIntroCb M k) ∧
    Runs Δ' B fMem [toVal target, toVal (introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq)]
      (toVal (decide (target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq))) (cMemI k) := by
  have hg0 := hg
  obtain ⟨hvB, -, -, hgc⟩ := hg
  have hwc : c.toRT.Width (k + 1) := NT.width_intro hw
  have hb : c.bag.card ≤ k + 2 := bag_card_le_of_width hwc
  have hwq : cq.Wf c.bag (k + 1) := tables_wf hgc cq hcq
  have hwt : target.Wf (insert v c.bag) (k + 1) := tables_wf hg0 target htg
  have hNcard : (nbrs (adjOfWord x) v c.bag).card ≤ k + 2 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hb
  have hsq : sz cq ≤ 128 * Yk k := tables_sz_le hgc hwc cq hcq
  have hst : sz target ≤ 128 * Yk k := tables_sz_le hg0 hw target htg
  have hY := Yk_ge k
  have hU1 : ∀ u ∈ c.bag, u ≤ UI M k := fun u hu => le_trans (hbagM u hu) (by unfold UI; omega)
  have hUY : 128 * Yk k ≤ UI M k := by unfold UI; omega
  have hmx : mx cq ≤ UI M k := mx_ct_le_of_wf hwq hU1 (by unfold UI; omega)
  have hC : cIntroCb M k + 40 < B := by
    have : cIntroCb M k + 40 ≤ cInC M k := by unfold cInC; omega
    have h2 : cInC M k ≤ (cInC M k + 2) ^ 2 := by nlinarith [cInC_ge M k]
    omega
  have hcb : Runs Δ' B E4.fIntroCb [toVal (k + 1, v, nbrs (adjOfWord x) v c.bag), toVal cq]
      (toVal (introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq)) (cIntroCb M k) := by
    have hBc : E3C.introCCost (UI M k + 1) (c.bag.card + (k + 1) + 2) + 40 < B := by
      have := introCCost_mono (W := UI M k + 1) (s := c.bag.card + (k + 1) + 2) (s' := 3 * (k + 2)) (by omega)
      unfold cIntroCb at hC; omega
    have := E4.introCb_runs hΔ.e4 B (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag cq hwq (UI M k)
      (le_trans hsq hUY) hmx (by unfold UI; omega) (by unfold UI; omega) (by unfold UI; omega) hBc
    refine this.mono ?_
    unfold cIntroCb
    have := introCCost_mono (W := UI M k + 1) (s := c.bag.card + (k + 1) + 2) (s' := 3 * (k + 2)) (by omega)
    omega
  refine ⟨hcb, ?_⟩
  have hlen : (introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq).length ≤ 2 ^ (1728 * Yk k) :=
    introC_length_le hb hwq
  have h := mem_runs hΔ.e4.l1 B (by nlinarith [cInC_ge M k]) target
    (introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq)
    (decide (target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq)) (by simp)
  refine h.mono ?_
  unfold cMemI
  have h1 : (30 * sz target + 24) * ((introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq).length + 1) ≤
      (30 * (128 * Yk k) + 24) * (2 ^ (1728 * Yk k) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem inCand_miss (x : List ℕ) (k v M : ℕ) (c : NT) (target cq : CT)
    (hg : (NT.intro v c).Good (adjOfWord x)) (hw : (NT.intro v c).toRT.Width (k + 1))
    (hcq : cq ∈ tables (adjOfWord x) k c) (htg : target ∈ tables (adjOfWord x) k (NT.intro v c))
    (hvM : v ≤ M) (hbagM : ∀ u ∈ c.bag, u ≤ M)
    (hmiss : target ∉ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq) (hB : (cInC M k + 2) ^ 2 < B) :
    Runs Δ' B fInCand [toVal ((k + 1, v, nbrs (adjOfWord x) v c.bag), x, k, c, c.bag, target), toVal cq]
      (toVal (none : Option RT)) (cInC M k) := by
  obtain ⟨h1, h2⟩ := inCand_calls hΔ B x k v M c target cq hg hw hcq htg hvM hbagM hB
  have hd : decide (target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq) = false := by simp [hmiss]
  rw [hd] at h2
  have hB500 : 500 < B := by
    have := cInC_ge M k
    have h2 : (300 + 2) ^ 2 ≤ (cInC M k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk1 : E4.fIntroCb < B := by show 389 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_inCand) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.iteF; apply Runs.evle ?hargs144579_1 ?hrun144579_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons);
     (on_goal 9 => apply Runs.evle ?hargs144579_10 ?hrun144579_10);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.fst);
     (on_goal 11 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
     (on_goal 13 => apply EvLe.var); (on_goal 14 => exact EvLL.nil); (on_goal 11 => rfl);
     (on_goal 11 => rfl); (on_goal 11 => assumption); (on_goal 9 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
  · unfold cInC; omega

theorem inCand_hit (x : List ℕ) (k v M : ℕ) (c : NT) (target cq : CT)
    (hg : (NT.intro v c).Good (adjOfWord x)) (hw : (NT.intro v c).toRT.Width (k + 1))
    (hcq : cq ∈ tables (adjOfWord x) k c) (htg : target ∈ tables (adjOfWord x) k (NT.intro v c))
    (hvM : v ≤ M) (hbagM : ∀ u ∈ c.bag, u ≤ M)
    (hhit : target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq) (t0 : RT)
    (hext : extract (adjOfWord x) k c cq = some t0) (E RI : ℕ)
    (hE : Runs Δ' B fExtract [toVal x, toVal k, toVal c, toVal cq] (toVal (extract (adjOfWord x) k c cq)) E)
    (hR : Runs Δ' B E5R.fRealIntro [Val.nat E3C.fIntroPlans, toVal (k + 1), toVal v,
      toVal (nbrs (adjOfWord x) v c.bag), toVal c.bag, toVal t0, toVal target]
      (toVal (realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t0 target)) RI)
    (hB : (cInC M k + E + RI + 2) ^ 2 < B) :
    Runs Δ' B fInCand [toVal ((k + 1, v, nbrs (adjOfWord x) v c.bag), x, k, c, c.bag, target), toVal cq]
      (toVal (realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t0 target)) (cInC M k + E + RI) := by
  have hB' : (cInC M k + 2) ^ 2 < B :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB
  obtain ⟨h1, h2⟩ := inCand_calls hΔ B x k v M c target cq hg hw hcq htg hvM hbagM hB'
  have hd : decide (target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq) = true := by simp [hhit]
  rw [hd] at h2
  rw [hext] at hE
  have hB500 : 1000 < B := by
    have := cInC_ge M k
    have h2 : (300 + 2) ^ 2 ≤ (cInC M k + E + RI + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk1 : E4.fIntroCb < B := by show 389 < B; omega
  have hk2 : E5R.fRealIntro < B := by show 504 < B; omega
  have hk3 : E3C.fIntroPlans < B := by show 325 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_inCand) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.iteT; apply Runs.evle ?hargs146437_1 ?hrun146437_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons);
     (on_goal 9 => apply Runs.evle ?hargs146437_10 ?hrun146437_10);
     (on_goal 13 => apply EvLL.cons); (on_goal 11 => apply EvLe.fst);
     (on_goal 11 => apply EvLe.var); (on_goal 13 => apply EvLL.cons);
     (on_goal 13 => apply EvLe.var); (on_goal 14 => exact EvLL.nil); (on_goal 11 => rfl);
     (on_goal 11 => rfl); (on_goal 11 => assumption); (on_goal 9 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.letE;
     apply Runs.evle ?hargs146437_25 ?hrun146437_25; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
     (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
     (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
     (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF; apply EvLe.isNatF;
     apply EvLe.var; rfl; rfl; rfl; apply Runs.evle ?hargs146437_55 ?hrun146437_55;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.lit);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.fst);
     (on_goal 4 => apply EvLe.var); (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.fst);
     (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.fst); (on_goal 7 => apply EvLe.var);
     (on_goal 11 => apply EvLL.cons); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.snd); (on_goal 11 => apply EvLe.fst);
     (on_goal 11 => apply EvLe.var); (on_goal 15 => apply EvLL.cons);
     (on_goal 15 => apply EvLe.fst); (on_goal 15 => apply EvLe.snd);
     (on_goal 15 => apply EvLe.snd); (on_goal 15 => apply EvLe.snd);
     (on_goal 15 => apply EvLe.snd); (on_goal 15 => apply EvLe.var);
     (on_goal 21 => apply EvLL.cons); (on_goal 21 => apply EvLe.snd);
     (on_goal 21 => apply EvLe.var); (on_goal 23 => apply EvLL.cons);
     (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.snd);
     (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.snd);
     (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.var);
     (on_goal 29 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · unfold cInC at *; omega

end intro

/-! ## join candidates (inner) -/

/-- the cost of the `joinC` call of a join candidate -/
def cJoinInner (k : ℕ) : ℕ := 14000 * (128 * Yk k + 1) * 2 ^ (1296 * Yk k) + 30

/-- the cost of the membership test of a join candidate -/
def cMemJ (k : ℕ) : ℕ := (30 * (128 * Yk k) + 24) * (2 ^ (432 * Yk k) + 1) + 8

/-- cost of a join candidate (without the recursions and `realJoin`) -/
def cJnC (k : ℕ) : ℕ := cJoinInner k + cMemJ k + 400

theorem cJnC_ge (k : ℕ) : 400 ≤ cJnC k := by unfold cJnC; omega

theorem cJnC_ge_k (k : ℕ) : k + 2 ≤ cJnC k := by
  have hP : 1 ≤ 2 ^ (1296 * Yk k) := Nat.one_le_two_pow
  have h := Nat.mul_le_mul_left (14000 * (128 * Yk k + 1)) hP
  have := lin_Yk k
  unfold cJnC cJoinInner
  omega

section join

variable {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ)

include hΔ

theorem jnCand_calls (x : List ℕ) (k : ℕ) (a b : NT) (target ca cb : CT)
    (hg : (NT.join a b).Good (adjOfWord x)) (hw : (NT.join a b).toRT.Width (k + 1))
    (hca : ca ∈ tables (adjOfWord x) k a) (hcb : cb ∈ tables (adjOfWord x) k b)
    (htg : target ∈ tables (adjOfWord x) k (NT.join a b)) (hB : (cJnC k + 2) ^ 2 < B) :
    Runs Δ' B E4.fJoinInner [toVal (k + 1, ca), toVal cb] (toVal (joinC (k + 1) ca cb)) (cJoinInner k) ∧
    Runs Δ' B fMem [toVal target, toVal (joinC (k + 1) ca cb)]
      (toVal (decide (target ∈ joinC (k + 1) ca cb))) (cMemJ k) := by
  have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good (adjOfWord x) a ∧ NT.Good (adjOfWord x) b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adjOfWord x u v = true ∨ adjOfWord x v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
  obtain ⟨hab, -, hga, hgb, -⟩ := hg'
  have hwa : a.toRT.Width (k + 1) := NT.width_join_left hw
  have hwb : b.toRT.Width (k + 1) := NT.width_join_right hw
  have hb : a.bag.card ≤ k + 2 := bag_card_le_of_width hwa
  have wa : ca.Wf a.bag (k + 1) := tables_wf hga ca hca
  have wb : cb.Wf a.bag (k + 1) := by rw [hab]; exact tables_wf hgb cb hcb
  have hsa : sz ca ≤ 128 * Yk k := tables_sz_le hga hwa ca hca
  have hsb : sz cb ≤ 128 * Yk k := tables_sz_le hgb hwb cb hcb
  have hst : sz target ≤ 128 * Yk k := tables_sz_le hg hw target htg
  have hY := Yk_ge k
  have hCj : 14000 * (128 * Yk k + 1) * 2 ^ (48 * (a.bag.card + (k + 1) + 2) ^ 3) ≤
      14000 * (128 * Yk k + 1) * 2 ^ (1296 * Yk k) := by
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold Yk
    have h1 : a.bag.card + (k + 1) + 2 ≤ 3 * (k + 2) := by omega
    have h2 : (a.bag.card + (k + 1) + 2) ^ 3 ≤ (3 * (k + 2)) ^ 3 := Nat.pow_le_pow_left h1 3
    calc 48 * (a.bag.card + (k + 1) + 2) ^ 3 ≤ 48 * (3 * (k + 2)) ^ 3 := Nat.mul_le_mul_left _ h2
      _ = 1296 * (k + 2) ^ 3 := by ring
  have hC : (cJoinInner k + 10) ^ 2 < B := by
    have : cJoinInner k + 10 ≤ cJnC k + 2 := by unfold cJnC; omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left this 2) hB
  refine ⟨?_, ?_⟩
  · have := E4.joinInner_runs hΔ.e4 B (k + 1) a.bag ca cb wa wb (128 * Yk k) (14000 * (128 * Yk k + 1) * 2 ^ (1296 * Yk k))
      hsa hsb hCj (by unfold cJoinInner at hC; nlinarith)
    exact this
  · have hlen : (joinC (k + 1) ca cb).length ≤ 2 ^ (432 * Yk k) := joinC_length_le_k hb wa wb
    have h := mem_runs hΔ.e4.l1 B (by nlinarith [cJnC_ge k]) target (joinC (k + 1) ca cb)
      (decide (target ∈ joinC (k + 1) ca cb)) (by simp)
    refine h.mono ?_
    unfold cMemJ
    have h1 : (30 * sz target + 24) * ((joinC (k + 1) ca cb).length + 1) ≤
        (30 * (128 * Yk k) + 24) * (2 ^ (432 * Yk k) + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem jnCand_miss (x : List ℕ) (k : ℕ) (a b : NT) (target ca cb : CT)
    (hg : (NT.join a b).Good (adjOfWord x)) (hw : (NT.join a b).toRT.Width (k + 1))
    (hca : ca ∈ tables (adjOfWord x) k a) (hcb : cb ∈ tables (adjOfWord x) k b)
    (htg : target ∈ tables (adjOfWord x) k (NT.join a b)) (hmiss : target ∉ joinC (k + 1) ca cb)
    (hB : (cJnC k + 2) ^ 2 < B) :
    Runs Δ' B fJnInner [toVal (ca, x, k, a, b, a.bag, target), toVal cb] (toVal (none : Option RT)) (cJnC k) := by
  obtain ⟨h1, h2⟩ := jnCand_calls hΔ B x k a b target ca cb hg hw hca hcb htg hB
  have hd : decide (target ∈ joinC (k + 1) ca cb) = false := by simp [hmiss]
  rw [hd] at h2
  have hB500 : 1000 < B := by
    have := cJnC_ge k
    have h2 : (400 + 2) ^ 2 ≤ (cJnC k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk1 : E4.fJoinInner < B := by show 391 < B; omega
  have hk2 : k + 1 < B := by
    have := cJnC_ge k
    have h3 : k + 2 ≤ cJnC k := cJnC_ge_k k
    have h2 : (cJnC k + 2) ^ 2 ≥ cJnC k + 2 := Nat.le_self_pow (by norm_num) _
    omega
  refine Runs.mk (hΔ.e6 _ _ Δ_jnInner) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.iteF; apply Runs.evle ?hargs151274_1 ?hrun151274_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
     (on_goal 10 => apply Runs.evle ?hargs151274_11 ?hrun151274_11);
     (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.cons);
     (on_goal 12 => apply EvLe.add); (on_goal 12 => apply EvLe.fst);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.var); (on_goal 16 => apply EvLe.lit);
     (on_goal 22 => apply EvLe.fst); (on_goal 22 => apply EvLe.var);
     (on_goal 26 => apply EvLL.cons); (on_goal 26 => apply EvLe.var);
     (on_goal 27 => exact EvLL.nil); (on_goal 12 => rfl); (on_goal 12 => omega);
     (on_goal 12 => rfl); (on_goal 12 => omega); (on_goal 12 => rfl); (on_goal 12 => rfl);
     (on_goal 12 => rfl); (on_goal 12 => assumption); (on_goal 10 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
  · unfold cJnC; omega

theorem jnCand_hit (x : List ℕ) (k : ℕ) (a b : NT) (target ca cb : CT)
    (hg : (NT.join a b).Good (adjOfWord x)) (hw : (NT.join a b).toRT.Width (k + 1))
    (hca : ca ∈ tables (adjOfWord x) k a) (hcb : cb ∈ tables (adjOfWord x) k b)
    (htg : target ∈ tables (adjOfWord x) k (NT.join a b)) (hhit : target ∈ joinC (k + 1) ca cb)
    (ta tb : RT) (hea : extract (adjOfWord x) k a ca = some ta) (heb : extract (adjOfWord x) k b cb = some tb)
    (Ea Eb RJ : ℕ)
    (hEa : Runs Δ' B fExtract [toVal x, toVal k, toVal a, toVal ca] (toVal (extract (adjOfWord x) k a ca)) Ea)
    (hEb : Runs Δ' B fExtract [toVal x, toVal k, toVal b, toVal cb] (toVal (extract (adjOfWord x) k b cb)) Eb)
    (hR : Runs Δ' B E5D.fRealJoin [toVal (k + 1), toVal a.bag, toVal ta, toVal tb, toVal target]
      (toVal (realJoin (k + 1) a.bag ta tb target)) RJ)
    (hB : (cJnC k + Ea + Eb + RJ + 2) ^ 2 < B) :
    Runs Δ' B fJnInner [toVal (ca, x, k, a, b, a.bag, target), toVal cb]
      (toVal (realJoin (k + 1) a.bag ta tb target)) (cJnC k + Ea + Eb + RJ) := by
  have hB' : (cJnC k + 2) ^ 2 < B := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB
  obtain ⟨h1, h2⟩ := jnCand_calls hΔ B x k a b target ca cb hg hw hca hcb htg hB'
  have hd : decide (target ∈ joinC (k + 1) ca cb) = true := by simp [hhit]
  rw [hd] at h2
  rw [hea] at hEa
  rw [heb] at hEb
  have hB500 : 1000 < B := by
    have := cJnC_ge k
    have h2 : (400 + 2) ^ 2 ≤ (cJnC k + Ea + Eb + RJ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hk1 : E4.fJoinInner < B := by show 391 < B; omega
  have hk2 : k + 1 < B := by
    have := cJnC_ge k
    have h3 : k + 2 ≤ cJnC k := cJnC_ge_k k
    have h2 : (cJnC k + 2) ^ 2 ≥ cJnC k + 2 := Nat.le_self_pow (by norm_num) _
    omega
  refine Runs.mk (hΔ.e6 _ _ Δ_jnInner) ?_
  simp only [toVal_pair]
  apply EvLe.mono
  · (apply EvLe.iteT; apply Runs.evle ?hargs153162_1 ?hrun153162_1; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
     (on_goal 3 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
     (on_goal 10 => apply Runs.evle ?hargs153162_11 ?hrun153162_11);
     (on_goal 14 => apply EvLL.cons); (on_goal 12 => apply EvLe.cons);
     (on_goal 12 => apply EvLe.add); (on_goal 12 => apply EvLe.fst);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.var); (on_goal 16 => apply EvLe.lit);
     (on_goal 22 => apply EvLe.fst); (on_goal 22 => apply EvLe.var);
     (on_goal 26 => apply EvLL.cons); (on_goal 26 => apply EvLe.var);
     (on_goal 27 => exact EvLL.nil); (on_goal 12 => rfl); (on_goal 12 => omega);
     (on_goal 12 => rfl); (on_goal 12 => omega); (on_goal 12 => rfl); (on_goal 12 => rfl);
     (on_goal 12 => rfl); (on_goal 12 => assumption); (on_goal 10 => exact EvLL.nil);
     (on_goal 3 => rfl); (on_goal 3 => assumption); simp; apply EvLe.letE;
     apply Runs.evle ?hargs153162_38 ?hrun153162_38; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
     (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
     (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
     (on_goal 15 => apply EvLe.var); (on_goal 17 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
     apply Runs.evle ?hargs153162_70 ?hrun153162_70; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.snd); (on_goal 6 => apply EvLe.var);
     (on_goal 10 => apply EvLL.cons); (on_goal 10 => apply EvLe.fst);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.snd);
     (on_goal 10 => apply EvLe.var); (on_goal 16 => apply EvLL.cons);
     (on_goal 16 => apply EvLe.var); (on_goal 17 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
     apply Runs.evle ?hargs153162_101 ?hrun153162_101; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.add); (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.snd);
     (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var); (on_goal 6 => apply EvLe.lit);
     (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.fst);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.snd);
     (on_goal 12 => apply EvLe.snd); (on_goal 12 => apply EvLe.var);
     (on_goal 19 => apply EvLL.cons); (on_goal 19 => apply EvLe.snd);
     (on_goal 19 => apply EvLe.var); (on_goal 21 => apply EvLL.cons);
     (on_goal 21 => apply EvLe.snd); (on_goal 21 => apply EvLe.var);
     (on_goal 23 => apply EvLL.cons); (on_goal 23 => apply EvLe.snd);
     (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.snd);
     (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.snd);
     (on_goal 23 => apply EvLe.snd); (on_goal 23 => apply EvLe.var);
     (on_goal 30 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · unfold cJnC at *; omega

end join

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bAsm` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

/-!
# the assembly lemmas of `fExtract` (callee facts as hypotheses, small contexts)
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord)

section asm

variable {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ)

include hΔ

theorem leaf_asm (x : List ℕ) (k : ℕ) (target : CT) (hB : 500 < B) :
    Runs Δ' B fExtract [toVal x, toVal k, toVal NT.leaf, toVal target]
      (toVal (some (RT.node ∅ []) : Option RT)) 10 := by
  refine Runs.mk (hΔ.e6 _ _ Δ_extract) ?_
  simp only [toVal_nt_leaf]
  apply EvLe.mono
  · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons;
     apply EvLe.lit; (on_goal 3 => apply EvLe.cons); (on_goal 3 => apply EvLe.lit);
     (on_goal 5 => apply EvLe.lit); omega; rfl; omega; simp; omega; rfl)
  · omega

theorem forget_ext_asm (x : List ℕ) (k y : ℕ) (c : NT) (target : CT) (T : List CT) (r : Option RT) (Ct Cs C : ℕ)
    (hB : 1000 < B) (hk : k + 1 < B)
    (hT : Runs Δ' B E4.fTables [toVal x, toVal k, toVal c] (toVal T) Ct)
    (hS : Runs Δ' B Lib4.fFindSome [Val.nat fFgCand, toVal (x, k, y, c, target), toVal T] (toVal r) Cs)
    (hC : 60 + Ct + Cs ≤ C) :
    Runs Δ' B fExtract [toVal x, toVal k, toVal (NT.forget y c), toVal target] (toVal r) C := by
  have h1 : fFgCand < B := by show 705 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_extract) ?_
  simp only [toVal_nt_forget, toVal_pair] at *
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
     apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
     rfl; rfl; rfl; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
     (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; simp; apply EvLe.letE;
     apply Runs.evle ?hargs154786_27 ?hrun154786_27; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply Runs.evle ?hargs154786_41 ?hrun154786_41; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLe.cons); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var); (on_goal 12 => apply EvLe.var);
     (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.var);
     (on_goal 19 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem intro_ext_asm (x : List ℕ) (k v : ℕ) (c : NT) (target : CT) (T : List CT) (N : Finset ℕ) (r : Option RT)
    (Ct Cbag Cnb Cs C : ℕ) (hB : 1000 < B) (hk : k + 1 < B)
    (hT : Runs Δ' B E4.fTables [toVal x, toVal k, toVal c] (toVal T) Ct)
    (hbag : Runs Δ' B E4.fNtBag [toVal c] (toVal c.bag) Cbag)
    (hnb : Runs Δ' B E4.fNbrs [toVal x, toVal v, toVal c.bag] (toVal N) Cnb)
    (hS : Runs Δ' B Lib4.fFindSome [Val.nat fInCand, toVal ((k + 1, v, N), x, k, c, c.bag, target), toVal T]
      (toVal r) Cs)
    (hC : 100 + Ct + Cbag + Cnb + Cs ≤ C) :
    Runs Δ' B fExtract [toVal x, toVal k, toVal (NT.intro v c), toVal target] (toVal r) C := by
  have h1 : fInCand < B := by show 706 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_extract) ?_
  simp only [toVal_nt_intro, toVal_pair] at *
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
     apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
     rfl; rfl; simp; apply EvLe.letE; apply Runs.evle ?hargs155630_17 ?hrun155630_17;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
     apply Runs.evle ?hargs155630_32 ?hrun155630_32; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply EvLe.letE; apply Runs.evle ?hargs155630_41 ?hrun155630_41;
     (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.snd);
     (on_goal 4 => apply EvLe.var); (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
     (on_goal 3 => assumption); apply Runs.evle ?hargs155630_55 ?hrun155630_55;
     (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.lit);
     (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.add); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLe.lit); (on_goal 11 => apply EvLe.cons);
     (on_goal 11 => apply EvLe.fst); (on_goal 11 => apply EvLe.snd);
     (on_goal 11 => apply EvLe.var); (on_goal 14 => apply EvLe.var);
     (on_goal 18 => apply EvLe.cons); (on_goal 18 => apply EvLe.var);
     (on_goal 19 => apply EvLe.cons); (on_goal 19 => apply EvLe.var);
     (on_goal 20 => apply EvLe.cons); (on_goal 20 => apply EvLe.snd);
     (on_goal 20 => apply EvLe.snd); (on_goal 20 => apply EvLe.var);
     (on_goal 23 => apply EvLe.cons); (on_goal 23 => apply EvLe.var);
     (on_goal 24 => apply EvLe.var); (on_goal 30 => apply EvLL.cons);
     (on_goal 30 => apply EvLe.var); (on_goal 31 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem join_ext_asm (x : List ℕ) (k : ℕ) (a b : NT) (target : CT) (Ta Tb : List CT) (r : Option RT)
    (Cta Ctb Cbag Cs C : ℕ) (hB : 1000 < B)
    (hTa : Runs Δ' B E4.fTables [toVal x, toVal k, toVal a] (toVal Ta) Cta)
    (hTb : Runs Δ' B E4.fTables [toVal x, toVal k, toVal b] (toVal Tb) Ctb)
    (hbag : Runs Δ' B E4.fNtBag [toVal a] (toVal a.bag) Cbag)
    (hS : Runs Δ' B Lib4.fFindSome [Val.nat fJnOuter, toVal ((x, k, a, b, a.bag, target), Tb), toVal Ta]
      (toVal r) Cs)
    (hC : 100 + Cta + Ctb + Cbag + Cs ≤ C) :
    Runs Δ' B fExtract [toVal x, toVal k, toVal (NT.join a b), toVal target] (toVal r) C := by
  have h1 : fJnOuter < B := by show 707 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_extract) ?_
  simp only [toVal_nt_join, toVal_pair] at *
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
     apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
     rfl; rfl; rfl; apply EvLe.iteF; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
     (on_goal 3 => apply EvLe.lit); rfl; omega; rfl; rfl; rfl; apply EvLe.letE;
     apply Runs.evle ?hargs156442_27 ?hrun156442_27; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
     apply Runs.evle ?hargs156442_42 ?hrun156442_42; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd); (on_goal 5 => apply EvLe.snd);
     (on_goal 5 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
     (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.letE;
     apply Runs.evle ?hargs156442_57 ?hrun156442_57; (on_goal 5 => apply EvLL.cons);
     (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
     apply Runs.evle ?hargs156442_65 ?hrun156442_65; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLe.cons); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.snd); (on_goal 9 => apply EvLe.var);
     (on_goal 12 => apply EvLe.cons); (on_goal 12 => apply EvLe.var);
     (on_goal 13 => apply EvLe.var); (on_goal 20 => apply EvLe.var);
     (on_goal 22 => apply EvLL.cons); (on_goal 22 => apply EvLe.var);
     (on_goal 23 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · omega

theorem jnOuter_asm (x : List ℕ) (k : ℕ) (a b : NT) (target ca : CT) (Tb : List CT) (r : Option RT) (Cs C : ℕ)
    (hB : 1000 < B)
    (hS : Runs Δ' B Lib4.fFindSome [Val.nat fJnInner, toVal (ca, x, k, a, b, a.bag, target), toVal Tb]
      (toVal r) Cs) (hC : 20 + Cs ≤ C) :
    Runs Δ' B fJnOuter [toVal ((x, k, a, b, a.bag, target), Tb), toVal ca] (toVal r) C := by
  have h1 : fJnInner < B := by show 708 < B; omega
  refine Runs.mk (hΔ.e6 _ _ Δ_jnOuter) ?_
  simp only [toVal_pair] at *
  apply EvLe.mono
  · (apply Runs.evle ?hargs156980_0 ?hrun156980_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLe.fst);
     (on_goal 5 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

end asm

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bNum2` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the node costs of `extract`

`Wx M k = Zc M k ^ pX` is the cost bound *per unit of `size²`*: `extract` on a nice tree with `s` nodes costs `≤ s² · Wx M k`.
The non-recursive work of a node is `≤ (its tables) + G`, with `G` from the table lengths (`Nt k = 2^(96 (k+2)^3)`),
the candidate costs (`cFgC`, `cInC`, `cJnC`) and the costs of `realIntro`/`realJoin` (`Zc^pRI`, `Zc^pRJ`).
The three numerical facts `cnode + G ≤ Wx` are the only arithmetic the induction needs.
-/

namespace Lax689794Proofs.Fun

namespace E6b

/-- the number of table entries: `≤ 2^(96 Yk)` -/
def Nt (k : ℕ) : ℕ := 2 ^ (96 * Yk k)

/-- non-recursive overhead of a forget node (besides `tables` and the recursion) -/
def Gf (k : ℕ) : ℕ := 60 + 24 * Nt k + 6 + Nt k * cFgC k + cFgC k

/-- of an introduce node -/
def Gi (M k : ℕ) : ℕ :=
  100 + 60 * M ^ 2 + ((k + 2) * (28 * M + 120) + 60) + 24 * Nt k + 6 + Nt k * cInC M k + cInC M k + Zc M k ^ pRI

/-- of a join node -/
def Gj (M k : ℕ) : ℕ :=
  100 + 60 * M ^ 2 + 24 * Nt k + 6 + Nt k * (20 + 24 * Nt k + 6 + Nt k * cJnC k) +
    (20 + 24 * Nt k + 6 + Nt k * cJnC k + cJnC k + Zc M k ^ pRJ)

/-! ### the numerical facts -/

theorem Nt_z (M k : ℕ) : Nt k ≤ Zc M k ^ 1 := by
  unfold Nt; exact b_pow M k _ 1 (by omega)

theorem cnode_z (M k : ℕ) : E4.cnode M k ≤ Zc M k ^ 18 := by
  unfold E4.cnode
  have hZ := Zc_big M k
  have h1 := zb_pow (b_M M k) 15
  have h2 : 2 ^ (4000 * (k + 2) ^ 3) ≤ Zc M k ^ 3 := b_pow M k _ 3 (by unfold Yk; omega)
  have := zb_mul h1 h2
  exact zb_mono this (by omega) (hZ1 hZ)

theorem cFgC_z (M k : ℕ) : cFgC k ≤ Zc M k ^ 18 := by
  unfold cFgC
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have h1 := zb_succ (zb_cmul (cnum (by norm_num : 128 ≤ 2 ^ 200) hZ) (b_Y M k)) hZ2'
  have h2 := zb_cmul (cnum (by norm_num : 7000 ≤ 2 ^ 200) hZ) (zb_pow h1 5)
  have h3 := zb_cmul (cnum (by norm_num : 30 ≤ 2 ^ 200) hZ) (zb_cmul (cnum (by norm_num : 128 ≤ 2 ^ 200) hZ) (b_Y M k))
  have h4 := zb_add' h2 h3 hZ2' (r := 16) (by omega) (by omega)
  have h5 := zb_add' h4 (zb_num (cnum (by norm_num : 200 ≤ 2 ^ 200) hZ)) hZ2' (r := 17) (by omega) (by omega)
  exact zb_mono h5 (by omega) (hZ1 hZ)

theorem cMem_z (M k e : ℕ) (he : e ≤ 1728 * Yk k) :
    (30 * (128 * Yk k) + 24) * (2 ^ e + 1) + 8 ≤ Zc M k ^ 9 := by
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have h1 := zb_add' (zb_cmul (cnum (by norm_num : 30 ≤ 2 ^ 200) hZ)
    (zb_cmul (cnum (by norm_num : 128 ≤ 2 ^ 200) hZ) (b_Y M k))) (zb_num (cnum (by norm_num : 24 ≤ 2 ^ 200) hZ)) hZ2'
    (r := 3) (by omega) (by omega)
  have h2 := zb_succ (b_pow M k e 1 (by omega)) hZ2'
  have h3 := zb_mul h1 h2
  have h4 := zb_add' h3 (zb_num (cnum (by norm_num : 8 ≤ 2 ^ 200) hZ)) hZ2' (r := 6) (by omega) (by omega)
  exact zb_mono h4 (by omega) (hZ1 hZ)

theorem cInC_z (M k : ℕ) : cInC M k ≤ Zc M k ^ 21 := by
  unfold cInC cIntroCb cMemI
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have h1 := zb_add' (introCCost_z M k) (zb_num (cnum (by norm_num : 30 ≤ 2 ^ 200) hZ)) hZ2' (r := 18) (by omega)
    (by omega)
  have h2 := cMem_z M k (1728 * Yk k) le_rfl
  have h3 := zb_add' h1 h2 hZ2' (r := 19) (by omega) (by omega)
  have h4 := zb_add' h3 (zb_num (cnum (by norm_num : 300 ≤ 2 ^ 200) hZ)) hZ2' (r := 20) (by omega) (by omega)
  exact zb_mono h4 (by omega) (hZ1 hZ)

theorem cJnC_z (M k : ℕ) : cJnC k ≤ Zc M k ^ 12 := by
  unfold cJnC cJoinInner cMemJ
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have h1 := zb_succ (zb_cmul (cnum (by norm_num : 128 ≤ 2 ^ 200) hZ) (b_Y M k)) hZ2'
  have hP : 2 ^ (1296 * Yk k) ≤ Zc M k ^ 1 := b_pow M k _ 1 (by omega)
  have h2 := zb_mul (zb_cmul (cnum (by norm_num : 14000 ≤ 2 ^ 200) hZ) h1) hP
  have h3 := zb_add' h2 (zb_num (cnum (by norm_num : 30 ≤ 2 ^ 200) hZ)) hZ2' (r := 8) (by omega) (by omega)
  have h4 := cMem_z M k (432 * Yk k) (by omega)
  have h5 := zb_add' h3 h4 hZ2' (r := 9) (by omega) (by omega)
  have h6 := zb_add' h5 (zb_num (cnum (by norm_num : 400 ≤ 2 ^ 200) hZ)) hZ2' (r := 10) (by omega) (by omega)
  exact zb_mono h6 (by omega) (hZ1 hZ)

theorem numX_forget (M k : ℕ) : E4.cnode M k + Gf k ≤ Wx M k := by
  unfold Gf Wx pX
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have hN := Nt_z M k
  have hc := zb_mono (cFgC_z M k) le_rfl (hZ1 hZ)
  have a := zb_add' (zb_num (cnum (by norm_num : 60 ≤ 2 ^ 200) hZ)) (zb_cmul (cnum (by norm_num : 24 ≤ 2 ^ 200) hZ) hN)
    hZ2' (r := 2) (by omega) (by omega)
  have b := zb_add' a (zb_num (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ)) hZ2' (r := 3) (by omega) (by omega)
  have c := zb_add' b (zb_mul hN hc) hZ2' (r := 19) (by omega) (by omega)
  have d := zb_add' c hc hZ2' (r := 20) (by omega) (by omega)
  have e := zb_add' (cnode_z M k) d hZ2' (r := 21) (by omega) (by omega)
  exact zb_mono e (by omega) (hZ1 hZ)

theorem numX_intro (M k : ℕ) : E4.cnode M k + Gi M k ≤ Wx M k := by
  unfold Gi Wx pX
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have hN := Nt_z M k
  have hM := b_M M k
  have hM' : M ≤ Zc M k ^ 1 := by omega
  have a1 := zb_cmul (cnum (by norm_num : 60 ≤ 2 ^ 200) hZ) (zb_pow hM' 2)
  have a2 := zb_addm (zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)) a1 hZ2'
  have b1 := zb_addm (zb_cmul (cnum (by norm_num : 28 ≤ 2 ^ 200) hZ) hM') (zb_num (cnum (by norm_num : 120 ≤ 2 ^ 200) hZ)) hZ2'
  have b2 := zb_addm (zb_mul (b_k M k) b1) (zb_num (cnum (by norm_num : 60 ≤ 2 ^ 200) hZ)) hZ2'
  have a3 := zb_addm a2 b2 hZ2'
  have a4 := zb_addm a3 (zb_cmul (cnum (by norm_num : 24 ≤ 2 ^ 200) hZ) hN) hZ2'
  have a5 := zb_addm a4 (zb_num (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ)) hZ2'
  have a6 := zb_addm a5 (zb_mul hN (cInC_z M k)) hZ2'
  have a7 := zb_addm a6 (cInC_z M k) hZ2'
  have hp : Zc M k ^ pRI ≤ Zc M k ^ 40 := by unfold pRI; exact le_refl _
  have a8 := zb_addm a7 hp hZ2'
  have a9 := zb_addm (cnode_z M k) a8 hZ2'
  exact zb_mono a9 (by norm_num) (hZ1 hZ)

theorem numX_join (M k : ℕ) : E4.cnode M k + Gj M k ≤ Wx M k := by
  unfold Gj Wx pX
  have hZ := Zc_big M k
  have hZ2' := hZ2 hZ
  have hN := Nt_z M k
  have hM := b_M M k
  have hM' : M ≤ Zc M k ^ 1 := by omega
  have hj := cJnC_z M k
  have a1 := zb_cmul (cnum (by norm_num : 60 ≤ 2 ^ 200) hZ) (zb_pow hM' 2)
  have a2 := zb_addm (zb_num (cnum (by norm_num : 100 ≤ 2 ^ 200) hZ)) a1 hZ2'
  have a3 := zb_addm a2 (zb_cmul (cnum (by norm_num : 24 ≤ 2 ^ 200) hZ) hN) hZ2'
  have a4 := zb_addm a3 (zb_num (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ)) hZ2'
  -- inner bracket `20 + 24 Nt + 6 + Nt * cJnC`
  have c1 := zb_addm (zb_num (cnum (by norm_num : 20 ≤ 2 ^ 200) hZ)) (zb_cmul (cnum (by norm_num : 24 ≤ 2 ^ 200) hZ) hN) hZ2'
  have c2 := zb_addm c1 (zb_num (cnum (by norm_num : 6 ≤ 2 ^ 200) hZ)) hZ2'
  have c3 := zb_addm c2 (zb_mul hN hj) hZ2'
  have c4 := zb_mul hN c3
  have a5 := zb_addm a4 c4 hZ2'
  -- last bracket
  have d1 := zb_addm c2 (zb_mul hN hj) hZ2'
  have d2 := zb_addm d1 hj hZ2'
  have hp : Zc M k ^ pRJ ≤ Zc M k ^ 50 := by unfold pRJ; exact le_refl _
  have d3 := zb_addm d2 hp hZ2'
  have a6 := zb_addm a5 d3 hZ2'
  have a7 := zb_addm (cnode_z M k) a6 hZ2'
  exact zb_mono a7 (by norm_num) (hZ1 hZ)

/-! ## the algebra of the recursion `s ↦ s²` -/

theorem alg_one (s cn G X : ℕ) (hs : 1 ≤ s) (hX : cn + G ≤ X) :
    s * cn + G + s ^ 2 * X ≤ (s + 1) ^ 2 * X := by
  have h1 : s * cn + G ≤ s * X := by nlinarith
  have h2 : (s + 1) ^ 2 * X = s ^ 2 * X + (2 * s + 1) * X := by ring
  nlinarith

theorem alg_two (a b cn G X : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hX : cn + G ≤ X) :
    (a + b) * cn + G + a ^ 2 * X + b ^ 2 * X ≤ (a + b + 1) ^ 2 * X := by
  have h1 : (a + b) * cn + G ≤ (a + b) * X := by nlinarith
  have h2 : (a + b + 1) ^ 2 * X = a ^ 2 * X + b ^ 2 * X + (2 * a * b + 2 * a + 2 * b + 1) * X := by ring
  have h3 : (a + b) * X ≤ (2 * a * b + 2 * a + 2 * b + 1) * X := Nat.mul_le_mul_right _ (by nlinarith)
  omega

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bMath3` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

/-!
# the first-hit facts of the extraction (from `extract_all`, `realIntro_spec`, `realJoin_spec`)

The Lean `findSome?` stops at the first candidate for which the branch condition holds *and* the recursive extraction succeeds.
These lemmas say that the second requirement is automatic: whenever the condition holds, the candidate returns `some`.  Hence
in the cost analysis the recursive calls happen for one candidate only (per side).
-/

namespace Lax689794Proofs.Fun

namespace E6b

open Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

/-- extraction of a table entry succeeds -/
theorem extract_some {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {nt : NT} (hg : nt.Good adj)
    (hW : nt.under ⊆ W) {c : CT} (hc : c ∈ tables adj k nt) :
    ∃ t, extract adj k nt c = some t ∧ PTD adj nt k t := by
  obtain ⟨⟨t, ht⟩, hsp⟩ := extract_all hs hg hW c hc
  exact ⟨t, ht, (hsp t ht).1⟩

theorem intro_hit_facts {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {v : ℕ} {c : NT}
    (hg : (NT.intro v c).Good adj) (hW : (NT.intro v c).under ⊆ W) {cq target : CT} (hcq : cq ∈ tables adj k c)
    (hhit : target ∈ introC (k + 1) v (nbrs adj v c.bag) cq) :
    ∃ t0, extract adj k c cq = some t0 ∧ PTD adj c k t0 ∧
      (realIntro (k + 1) v (nbrs adj v c.bag) c.bag t0 target).isSome = true := by
  have hgc := hg.2.2.2
  have hWc : c.under ⊆ W := fun x hx => hW (Finset.mem_insert_of_mem hx)
  have hvW : v ∈ W := hW (Finset.mem_insert_self _ _)
  have hsym : ∀ u ∈ c.under, adj u v = true → adj v u = true := by
    intro u hu h
    rw [← hs u (hWc hu) v hvW]; exact h
  obtain ⟨⟨t0, ht0⟩, hsp⟩ := extract_all hs hgc hWc cq hcq
  obtain ⟨p0, d0⟩ := hsp t0 ht0
  obtain ⟨t', ht', -⟩ := realIntro_spec hg hsym p0 d0 hhit
  exact ⟨t0, ht0, p0, by simp [ht']⟩

theorem join_hit_facts {adj : Adj} {k : ℕ} {W : Finset ℕ} (hs : adj.SymmOn W) {a b : NT}
    (hg : (NT.join a b).Good adj) (hW : (NT.join a b).under ⊆ W) {ca cb target : CT}
    (hca : ca ∈ tables adj k a) (hcb : cb ∈ tables adj k b) (hhit : target ∈ CT.joinC (k + 1) ca cb) :
    ∃ ta tb, extract adj k a ca = some ta ∧ extract adj k b cb = some tb ∧ PTD adj a k ta ∧ PTD adj b k tb ∧
      (realJoin (k + 1) a.bag ta tb target).isSome = true := by
  have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good adj a ∧ NT.Good adj b ∧
    (∀ u ∈ a.under, ∀ v ∈ b.under, (adj u v = true ∨ adj v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
  obtain ⟨hab, -, hga, hgb, -⟩ := hg'
  have hWa : a.under ⊆ W := fun x hx => hW (Finset.mem_union_left _ hx)
  have hWb : b.under ⊆ W := fun x hx => hW (Finset.mem_union_right _ hx)
  obtain ⟨⟨ta, hta⟩, hspa⟩ := extract_all hs hga hWa ca hca
  obtain ⟨⟨tb, htb⟩, hspb⟩ := extract_all hs hgb hWb cb hcb
  obtain ⟨pa, da⟩ := hspa ta hta
  obtain ⟨pb, db⟩ := hspb tb htb
  rw [← hab] at db
  obtain ⟨t, ht, -⟩ := realJoin_spec hg pa pb da db hhit
  exact ⟨ta, tb, hta, htb, pa, pb, by simp [ht]⟩

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bRun` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 2000000

/-!
# `fExtract` computes `extract` — the induction over the nice tree

`extract_runs`: for a good nice tree of width `≤ k+1` (labels and size `≤ M`, `adjOfWord x` symmetric on a set `W` containing
the vertices below `nt`), and every table entry `target`, `fExtract` computes `extract (adjOfWord x) k nt target` within
`nt.size² · Wx M k` steps.

The recursion of the Lean function: one recursive extraction per node (forget/introduce) or per side (join), *for the
first candidate whose branch condition holds*: this candidate always succeeds (`E6bMath3`), so the `findSome?` stops there.
Every other candidate costs `Cn` (condition test only).  Recurrence: `ε(s) ≤ s·cnode + G + ε(s-1)` gives `ε(s) ≤ s²·Wx`.
-/

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lib1 Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord)

theorem size_pos (nt : NT) : 1 ≤ nt.size := by
  cases nt <;> simp [NT.size] <;> omega

theorem Wx_ge (M k : ℕ) : 1000 ≤ Wx M k :=
  le_trans (E4.cnode_ge M k) (le_trans (Nat.le_add_right _ _) (numX_forget M k))

theorem sq_Wx_ge (M k s : ℕ) (hs : 1 ≤ s) : 1000 ≤ s ^ 2 * Wx M k := by
  have := Wx_ge M k
  have h : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
  nlinarith

theorem hB_of_sq {B : ℕ} (M k s : ℕ) (hs : 1 ≤ s) (hB : (s ^ 2 * Wx M k + 2) ^ 2 < B) : 1000 < B := by
  have := sq_Wx_ge M k s hs
  have h2 : (1000 + 2) ^ 2 ≤ (s ^ 2 * Wx M k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem hBm_of {B : ℕ} {C : ℕ} (hB : (C + 2) ^ 2 < B) : ∀ y, y ≤ C → (y + 2) ^ 2 < B :=
  fun y hy => lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB

theorem k1_of_hk {B k : ℕ} (hk : k + 2 < B) : k + 1 < B := by omega

theorem extract_runs {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ') (B : ℕ) (x : List ℕ) (k M : ℕ) {W : Finset ℕ}
    (hs : (adjOfWord x).SymmOn W) (hxM : x.length ≤ M) (hn : (nOfWord x) ^ 2 < B) (hk : k + 2 < B) :
    ∀ nt : NT, nt.Good (adjOfWord x) → nt.under ⊆ W → nt.toRT.Width (k + 1) → sz nt ≤ M → mx nt ≤ M →
      (nt.size ^ 2 * Wx M k + 2) ^ 2 < B → ∀ target ∈ tables (adjOfWord x) k nt,
      Runs Δ' B fExtract [toVal x, toVal k, toVal nt, toVal target]
        (toVal (extract (adjOfWord x) k nt target)) (nt.size ^ 2 * Wx M k) := by
  intro nt
  induction nt with
  | leaf =>
    intro hg hW hw hsM hmM hB target htg
    have hB1000 := hB_of_sq M k _ (size_pos NT.leaf) hB
    have e : extract (adjOfWord x) k NT.leaf target = some (RT.node ∅ []) := rfl
    rw [e]
    refine (leaf_asm hΔ B x k target (by omega)).mono ?_
    have := sq_Wx_ge M k _ (size_pos NT.leaf)
    omega
  | forget y c ih =>
    intro hg hW hw hsM hmM hB target htg
    have hsize : (NT.forget y c).size = c.size + 1 := rfl
    have hcpos := size_pos c
    have hB1000 := hB_of_sq M k _ (size_pos (NT.forget y c)) hB
    have hgc : c.Good (adjOfWord x) := hg.2
    have hWc : c.under ⊆ W := hW
    have hwc : c.toRT.Width (k + 1) := NT.width_forget hw
    have hsc : sz c ≤ M := by have := sz_nt_forget y c; omega
    have hmc : mx c ≤ M := le_trans (E4.mx_forget_le y c) hmM
    have hBm := hBm_of hB
    have hcn := E4.cnode_ge M k
    have hX := Wx_ge M k
    have hsqc : c.size ^ 2 * Wx M k ≤ (c.size + 1) ^ 2 * Wx M k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have hnum := numX_forget M k
    have hBc : (c.size ^ 2 * Wx M k + 2) ^ 2 < B := by
      have := hBm (c.size ^ 2 * Wx M k) (by rw [hsize]; exact hsqc); exact this
    have hcs : c.size * E4.cnode M k ≤ (c.size + 1) ^ 2 * Wx M k := by
      have : c.size * E4.cnode M k ≤ c.size * Wx M k := Nat.mul_le_mul_left _ (by omega)
      have h2 : c.size * Wx M k ≤ c.size ^ 2 * Wx M k := by
        have : c.size ≤ c.size ^ 2 := Nat.le_self_pow (by norm_num) _
        exact Nat.mul_le_mul_right _ this
      omega
    have hBt : (c.size * E4.cnode M k + 2) ^ 2 < B := by
      have := hBm (c.size * E4.cnode M k) (by rw [hsize]; exact hcs); exact this
    have hT := E4.tables_runs hΔ.e4 B x k M hxM hn hk c hgc hwc hsc hmc hBt
    have hIH : ∀ cq ∈ tables (adjOfWord x) k c, Runs Δ' B fExtract [toVal x, toVal k, toVal c, toVal cq]
        (toVal (extract (adjOfWord x) k c cq)) (c.size ^ 2 * Wx M k) :=
      fun cq hcq => ih hgc hWc hwc hsc hmc hBc cq hcq
    have hszq : ∀ cq ∈ tables (adjOfWord x) k c, sz cq ≤ 128 * Yk k := fun cq hcq => tables_sz_le hgc hwc cq hcq
    have hsz_t : sz target ≤ 128 * Yk k := tables_sz_le hg hw target htg
    have hTlen : (tables (adjOfWord x) k c).length ≤ Nt k := tables_length_le_pow hgc hwc
    have hcF : cFgC k + c.size ^ 2 * Wx M k + 2 ≤ (c.size + 1) ^ 2 * Wx M k + 2 := by
      have : cFgC k ≤ Gf k := by unfold Gf; omega
      have h2 : cFgC k + c.size ^ 2 * Wx M k ≤ (c.size + 1) ^ 2 * Wx M k := by
        have := alg_one c.size (E4.cnode M k) (Gf k) (Wx M k) hcpos hnum
        omega
      omega
    have hf : ∀ cq ∈ tables (adjOfWord x) k c, Runs Δ' B fFgCand [toVal (x, k, y, c, target), toVal cq]
        (toVal (if CT.forgetC y cq = target then extract (adjOfWord x) k c cq else none))
        (if CT.forgetC y cq = target then cFgC k + c.size ^ 2 * Wx M k else cFgC k) := by
      intro cq hcq
      by_cases hc : CT.forgetC y cq = target
      · simp only [hc, if_true]
        exact fgCand_hit' hΔ B x k y c cq target (hszq cq hcq) hc _ (hIH cq hcq)
          (by have := hBm (cFgC k + c.size ^ 2 * Wx M k) (by rw [hsize]; omega); exact this)
      · simp only [hc, if_false]
        exact fgCand_miss hΔ B x k y c target cq (hszq cq hcq) hsz_t hc
          (by have := hBm (cFgC k) (by rw [hsize]; have : cFgC k ≤ Gf k := by unfold Gf; omega
                                       have := alg_one c.size (E4.cnode M k) (Gf k) (Wx M k) hcpos hnum
                                       omega); exact this)
    have hnone : ∀ cq ∈ tables (adjOfWord x) k c,
        (if CT.forgetC y cq = target then extract (adjOfWord x) k c cq else none) = none →
        (if CT.forgetC y cq = target then cFgC k + c.size ^ 2 * Wx M k else cFgC k) ≤ cFgC k := by
      intro cq hcq hnn
      by_cases hc : CT.forgetC y cq = target
      · exfalso
        obtain ⟨t, ht, -⟩ := extract_some hs hgc hWc hcq
        simp only [hc, if_true, ht] at hnn
        cases hnn
      · simp [hc]
    have hsome : ∀ cq ∈ tables (adjOfWord x) k c,
        ((if CT.forgetC y cq = target then extract (adjOfWord x) k c cq else none)).isSome = true →
        (if CT.forgetC y cq = target then cFgC k + c.size ^ 2 * Wx M k else cFgC k) ≤
          cFgC k + c.size ^ 2 * Wx M k := by
      intro cq hcq _
      by_cases hc : CT.forgetC y cq = target <;> simp [hc]
    have hfind := findSome_first_runs hΔ.e4.l4 B fFgCand (toVal (x, k, y, c, target))
      (fun cq => if CT.forgetC y cq = target then extract (adjOfWord x) k c cq else none)
      (fun cq => if CT.forgetC y cq = target then cFgC k + c.size ^ 2 * Wx M k else cFgC k)
      (tables (adjOfWord x) k c) (cFgC k) (cFgC k + c.size ^ 2 * Wx M k) hf hnone hsome (by omega)
    have e : extract (adjOfWord x) k (NT.forget y c) target = (tables (adjOfWord x) k c).findSome?
        (fun cq => if CT.forgetC y cq = target then extract (adjOfWord x) k c cq else none) := rfl
    rw [e]
    refine forget_ext_asm hΔ B x k y c target _ _ _ _ _ hB1000 (k1_of_hk hk) hT hfind ?_
    have h1 : 24 * (tables (adjOfWord x) k c).length ≤ 24 * Nt k := by omega
    have h2 : (tables (adjOfWord x) k c).length * cFgC k ≤ Nt k * cFgC k := Nat.mul_le_mul_right _ hTlen
    have h3 := alg_one c.size (E4.cnode M k) (Gf k) (Wx M k) hcpos hnum
    unfold Gf at h3
    rw [hsize]
    omega
  | join a b iha ihb =>
    intro hg hW hw hsM hmM hB target htg
    have hsize : (NT.join a b).size = a.size + b.size + 1 := rfl
    have hapos := size_pos a
    have hbpos := size_pos b
    have hB1000 := hB_of_sq M k _ (size_pos (NT.join a b)) hB
    have hg0 := hg
    have hg' : a.bag = b.bag ∧ a.under ∩ b.under ⊆ a.bag ∧ NT.Good (adjOfWord x) a ∧ NT.Good (adjOfWord x) b ∧
      (∀ u ∈ a.under, ∀ v ∈ b.under, (adjOfWord x u v = true ∨ adjOfWord x v u = true) → u ∈ a.bag ∨ v ∈ a.bag) := hg
    obtain ⟨hab, -, hga, hgb, -⟩ := hg'
    have hWa : a.under ⊆ W := fun z hz => hW (Finset.mem_union_left _ hz)
    have hWb : b.under ⊆ W := fun z hz => hW (Finset.mem_union_right _ hz)
    have hwa : a.toRT.Width (k + 1) := NT.width_join_left hw
    have hwb : b.toRT.Width (k + 1) := NT.width_join_right hw
    have hsab := sz_nt_join a b
    have hsa : sz a ≤ M := by omega
    have hsb : sz b ≤ M := by omega
    have hma : mx a ≤ M := le_trans (E4.mx_join_left_le a b) hmM
    have hmb : mx b ≤ M := le_trans (E4.mx_join_right_le a b) hmM
    have haM : a.size ≤ M := E4.size_le_M hsa
    have hbM : b.size ≤ M := E4.size_le_M hsb
    have hBm := hBm_of hB
    have hcn := E4.cnode_ge M k
    have hX := Wx_ge M k
    have hnum := numX_join M k
    have hAlg := alg_two a.size b.size (E4.cnode M k) (Gj M k) (Wx M k) hapos hbpos hnum
    have hEa : a.size ^ 2 * Wx M k ≤ (a.size + b.size + 1) ^ 2 * Wx M k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have hEb : b.size ^ 2 * Wx M k ≤ (a.size + b.size + 1) ^ 2 * Wx M k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have hBa : (a.size ^ 2 * Wx M k + 2) ^ 2 < B := by
      have := hBm (a.size ^ 2 * Wx M k) (by rw [hsize]; exact hEa); exact this
    have hBb : (b.size ^ 2 * Wx M k + 2) ^ 2 < B := by
      have := hBm (b.size ^ 2 * Wx M k) (by rw [hsize]; exact hEb); exact this
    have hcsa : a.size * E4.cnode M k ≤ (a.size + b.size + 1) ^ 2 * Wx M k := by
      have h1 : a.size * E4.cnode M k ≤ a.size * Wx M k := Nat.mul_le_mul_left _ (by omega)
      have h2 : a.size * Wx M k ≤ (a.size + b.size + 1) ^ 2 * Wx M k := Nat.mul_le_mul_right _ (by nlinarith)
      omega
    have hcsb : b.size * E4.cnode M k ≤ (a.size + b.size + 1) ^ 2 * Wx M k := by
      have h1 : b.size * E4.cnode M k ≤ b.size * Wx M k := Nat.mul_le_mul_left _ (by omega)
      have h2 : b.size * Wx M k ≤ (a.size + b.size + 1) ^ 2 * Wx M k := Nat.mul_le_mul_right _ (by nlinarith)
      omega
    have hTa := E4.tables_runs hΔ.e4 B x k M hxM hn hk a hga hwa hsa hma
      (by have := hBm (a.size * E4.cnode M k) (by rw [hsize]; exact hcsa); exact this)
    have hTb := E4.tables_runs hΔ.e4 B x k M hxM hn hk b hgb hwb hsb hmb
      (by have := hBm (b.size * E4.cnode M k) (by rw [hsize]; exact hcsb); exact this)
    have hbag := E4.ntBag_runs hΔ.e4 B (by omega) a
    have hTalen : (tables (adjOfWord x) k a).length ≤ Nt k := tables_length_le_pow hga hwa
    have hTblen : (tables (adjOfWord x) k b).length ≤ Nt k := tables_length_le_pow hgb hwb
    -- the pieces of the cost
    have hGj : cJnC k + Zc M k ^ pRJ ≤ Gj M k := by unfold Gj; omega
    have hEh : cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ ≤
        (a.size + b.size + 1) ^ 2 * Wx M k := by omega
    have hEh' : ∀ y, y ≤ cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ →
        (y + 2) ^ 2 < B := fun y hy => hBm y (by rw [hsize]; omega)
    -- the candidates
    obtain ⟨fin, hfin⟩ : ∃ fin : CT → CT → Option RT, fin = fun ca cb =>
        if target ∈ joinC (k + 1) ca cb then
          (extract (adjOfWord x) k a ca).bind (fun ta => (extract (adjOfWord x) k b cb).bind
            (fun tb => realJoin (k + 1) a.bag ta tb target)) else none := ⟨_, rfl⟩
    obtain ⟨cfin, hcfin⟩ : ∃ cfin : CT → CT → ℕ, cfin = fun ca cb =>
        if target ∈ joinC (k + 1) ca cb then
          cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ else cJnC k := ⟨_, rfl⟩
    have hfin_run : ∀ ca ∈ tables (adjOfWord x) k a, ∀ cb ∈ tables (adjOfWord x) k b,
        Runs Δ' B fJnInner [toVal (ca, x, k, a, b, a.bag, target), toVal cb] (toVal (fin ca cb)) (cfin ca cb) := by
      intro ca hca cb hcb
      subst hfin hcfin
      by_cases hm : target ∈ joinC (k + 1) ca cb
      · simp only [hm, if_true]
        obtain ⟨ta, tb, hea, heb, hpa, hpb, -⟩ := join_hit_facts hs hg0 hW hca hcb hm
        have hsza := extract_sz_le hs hga hWa hwa ca hca ta hea
        have hszb := extract_sz_le hs hgb hWb hwb cb hcb tb heb
        have hR := realJoin_at hΔ B hg0 hw hpa hpb htg hsza hszb haM hbM
          (by have := hEh' (Zc M k ^ pRJ) (by omega); exact this)
        have := jnCand_hit hΔ B x k a b target ca cb hg0 hw hca hcb htg hm ta tb hea heb
          (a.size ^ 2 * Wx M k) (b.size ^ 2 * Wx M k) (Zc M k ^ pRJ)
          (iha hga hWa hwa hsa hma hBa ca hca) (ihb hgb hWb hwb hsb hmb hBb cb hcb) hR
          (by have := hEh' (cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ) le_rfl; exact this)
        rw [hea, heb, Option.bind_some, Option.bind_some]
        exact this
      · simp only [hm, if_false]
        exact jnCand_miss hΔ B x k a b target ca cb hg0 hw hca hcb htg hm
          (by have := hEh' (cJnC k) (by omega); exact this)
    -- classification of the candidates by value
    have hfin_none : ∀ ca ∈ tables (adjOfWord x) k a, ∀ cb ∈ tables (adjOfWord x) k b,
        fin ca cb = none → cfin ca cb ≤ cJnC k := by
      intro ca hca cb hcb hnn
      subst hfin hcfin
      by_cases hm : target ∈ joinC (k + 1) ca cb
      · exfalso
        obtain ⟨ta, tb, hea, heb, -, -, hsome⟩ := join_hit_facts hs hg0 hW hca hcb hm
        simp only [hm, if_true, hea, heb, Option.bind_some] at hnn
        simp [hnn] at hsome
      · simp [hm]
    have hfin_cond : ∀ ca ∈ tables (adjOfWord x) k a, ∀ cb ∈ tables (adjOfWord x) k b,
        (fin ca cb).isSome = true → target ∈ joinC (k + 1) ca cb := by
      intro ca hca cb hcb hsm
      subst hfin
      by_contra hm
      simp [hm] at hsm
    have hfin_some : ∀ ca ∈ tables (adjOfWord x) k a, ∀ cb ∈ tables (adjOfWord x) k b,
        target ∈ joinC (k + 1) ca cb → (fin ca cb).isSome = true := by
      intro ca hca cb hcb hm
      subst hfin
      obtain ⟨ta, tb, hea, heb, -, -, hsome⟩ := join_hit_facts hs hg0 hW hca hcb hm
      simp only [hm, if_true, hea, heb, Option.bind_some]
      exact hsome
    have hcfin_le : ∀ ca cb, cfin ca cb ≤ cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ := by
      intro ca cb; subst hcfin
      by_cases hm : target ∈ joinC (k + 1) ca cb
      · simp only [hm, if_true, le_refl]
      · simp only [hm, if_false]; omega
    -- the inner search (per `ca`)
    have hinner : ∀ ca ∈ tables (adjOfWord x) k a,
        Runs Δ' B Lib4.fFindSome
          [Val.nat fJnInner, toVal (ca, x, k, a, b, a.bag, target), toVal (tables (adjOfWord x) k b)]
          (toVal ((tables (adjOfWord x) k b).findSome? (fin ca)))
          (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k +
            (if ((tables (adjOfWord x) k b).findSome? (fin ca)).isSome then
              cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ else 0)) := by
      intro ca hca
      by_cases hA : ((tables (adjOfWord x) k b).findSome? (fin ca)).isSome = true
      · rw [if_pos hA]
        exact findSome_first_runs hΔ.e4.l4 B fJnInner (toVal (ca, x, k, a, b, a.bag, target)) (fin ca) (cfin ca)
          (tables (adjOfWord x) k b) (cJnC k)
          (cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ) (hfin_run ca hca)
          (fun cb hcb hnn => hfin_none ca hca cb hcb hnn) (fun cb hcb _ => hcfin_le ca cb) (by omega)
      · rw [if_neg hA]
        have := findSome_first_runs hΔ.e4.l4 B fJnInner (toVal (ca, x, k, a, b, a.bag, target)) (fin ca) (cfin ca)
          (tables (adjOfWord x) k b) (cJnC k) 0 (hfin_run ca hca)
          (fun cb hcb hnn => hfin_none ca hca cb hcb hnn)
          (fun cb hcb hsm => by
            exfalso
            apply hA
            rw [List.findSome?_isSome_iff]
            exact ⟨cb, hcb, hsm⟩) (by omega)
        simpa using this
    -- the outer candidate and the outer search
    obtain ⟨fout, hfout⟩ : ∃ fout : CT → Option RT, fout = fun ca => (tables (adjOfWord x) k b).findSome? (fin ca) :=
      ⟨_, rfl⟩
    have hout : ∀ ca ∈ tables (adjOfWord x) k a,
        Runs Δ' B fJnOuter [toVal ((x, k, a, b, a.bag, target), tables (adjOfWord x) k b), toVal ca]
          (toVal (fout ca))
          (20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k +
            (if (fout ca).isSome then
              cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ else 0))) := by
      intro ca hca
      subst hfout
      exact jnOuter_asm hΔ B x k a b target ca _ _ _ _ hB1000 (hinner ca hca) le_rfl
    have hout_none : ∀ ca ∈ tables (adjOfWord x) k a, fout ca = none →
        20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k +
            (if (fout ca).isSome then
              cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ else 0)) ≤
        20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k) := by
      intro ca hca hnn
      rw [hnn]; simp
    have hout_some : ∀ ca ∈ tables (adjOfWord x) k a, (fout ca).isSome = true →
        20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k +
            (if (fout ca).isSome then
              cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ else 0)) ≤
        20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k) +
          (cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ) := by
      intro ca hca hsm
      rw [if_pos hsm]; omega
    have hfind := findSome_first_runs hΔ.e4.l4 B fJnOuter
      (toVal ((x, k, a, b, a.bag, target), tables (adjOfWord x) k b)) fout
      (fun ca => 20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k +
            (if (fout ca).isSome then
              cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ else 0)))
      (tables (adjOfWord x) k a)
      (20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k))
      (20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k) +
          (cJnC k + a.size ^ 2 * Wx M k + b.size ^ 2 * Wx M k + Zc M k ^ pRJ))
      hout hout_none hout_some (by omega)
    have e : extract (adjOfWord x) k (NT.join a b) target =
        (tables (adjOfWord x) k a).findSome? fout := by
      subst hfout hfin; rfl
    rw [e]
    refine join_ext_asm hΔ B x k a b target _ _ _ _ _ _ _ _ hB1000 hTa hTb hbag hfind ?_
    have h1 : 24 * (tables (adjOfWord x) k a).length ≤ 24 * Nt k := by omega
    have h2 : 24 * (tables (adjOfWord x) k b).length ≤ 24 * Nt k := by omega
    have h3 : (tables (adjOfWord x) k b).length * cJnC k ≤ Nt k * cJnC k := Nat.mul_le_mul_right _ hTblen
    have h4 : (tables (adjOfWord x) k a).length *
        (20 + (24 * (tables (adjOfWord x) k b).length + 6 + (tables (adjOfWord x) k b).length * cJnC k)) ≤
        Nt k * (20 + 24 * Nt k + 6 + Nt k * cJnC k) := Nat.mul_le_mul hTalen (by omega)
    have h5 : 60 * sz a ^ 2 ≤ 60 * M ^ 2 := E4.sz_sq_le hsa
    have h6 : (a.size + b.size) * E4.cnode M k = a.size * E4.cnode M k + b.size * E4.cnode M k := by ring
    unfold Gj at hAlg
    rw [hsize]
    omega
  | intro v c ih =>
    intro hg hW hw hsM hmM hB target htg
    have hsize : (NT.intro v c).size = c.size + 1 := rfl
    have hcpos := size_pos c
    have hB1000 := hB_of_sq M k _ (size_pos (NT.intro v c)) hB
    have hg0 := hg
    obtain ⟨hvB, -, -, hgc⟩ := hg
    have hWc : c.under ⊆ W := fun z hz => hW (Finset.mem_insert_of_mem hz)
    have hwc : c.toRT.Width (k + 1) := NT.width_intro hw
    have hsc : sz c ≤ M := by have := sz_nt_intro v c; omega
    have hmc : mx c ≤ M := le_trans (E4.mx_intro_le v c) hmM
    have hcM : c.size ≤ M := E4.size_le_M hsc
    have hvM : v ≤ M := le_trans (le_mx_nt (NT.intro v c) (by simp [NT.mentioned])) hmM
    have hbagM : ∀ u ∈ c.bag, u ≤ M := fun u hu => le_trans (le_mx_nt c (E4.bag_subset_mentioned c hu)) hmc
    have hBm := hBm_of hB
    have hcn := E4.cnode_ge M k
    have hX := Wx_ge M k
    have hnum := numX_intro M k
    have hsqc : c.size ^ 2 * Wx M k ≤ (c.size + 1) ^ 2 * Wx M k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    have hBc : (c.size ^ 2 * Wx M k + 2) ^ 2 < B := by
      have := hBm (c.size ^ 2 * Wx M k) (by rw [hsize]; exact hsqc); exact this
    have hcs : c.size * E4.cnode M k ≤ (c.size + 1) ^ 2 * Wx M k := by
      have : c.size * E4.cnode M k ≤ c.size * Wx M k := Nat.mul_le_mul_left _ (by omega)
      have h2 : c.size * Wx M k ≤ c.size ^ 2 * Wx M k := by
        have : c.size ≤ c.size ^ 2 := Nat.le_self_pow (by norm_num) _
        exact Nat.mul_le_mul_right _ this
      omega
    have hBt : (c.size * E4.cnode M k + 2) ^ 2 < B := by
      have := hBm (c.size * E4.cnode M k) (by rw [hsize]; exact hcs); exact this
    have hT := E4.tables_runs hΔ.e4 B x k M hxM hn hk c hgc hwc hsc hmc hBt
    have hbag := E4.ntBag_runs hΔ.e4 B (by omega) c
    have hnb := E4.nbrs_runs hΔ.e4 B x v c.bag (by omega) hn
    have hcard : c.bag.card ≤ k + 2 := bag_card_le_of_width hwc
    have hIH : ∀ cq ∈ tables (adjOfWord x) k c, Runs Δ' B fExtract [toVal x, toVal k, toVal c, toVal cq]
        (toVal (extract (adjOfWord x) k c cq)) (c.size ^ 2 * Wx M k) :=
      fun cq hcq => ih hgc hWc hwc hsc hmc hBc cq hcq
    have hTlen : (tables (adjOfWord x) k c).length ≤ Nt k := tables_length_le_pow hgc hwc
    have hG : cInC M k + Zc M k ^ pRI ≤ Gi M k := by unfold Gi; omega
    have hAlg := alg_one c.size (E4.cnode M k) (Gi M k) (Wx M k) hcpos hnum
    have hEh : cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI ≤ (c.size + 1) ^ 2 * Wx M k := by omega
    have hRI : Zc M k ^ pRI + 2 ≤ (c.size + 1) ^ 2 * Wx M k + 2 := by omega
    have hcI : cInC M k + 2 ≤ (c.size + 1) ^ 2 * Wx M k + 2 := by omega
    have hf : ∀ cq ∈ tables (adjOfWord x) k c, Runs Δ' B fInCand
        [toVal ((k + 1, v, nbrs (adjOfWord x) v c.bag), x, k, c, c.bag, target), toVal cq]
        (toVal (if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          (extract (adjOfWord x) k c cq).bind
            (fun t => realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t target) else none))
        (if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI else cInC M k) := by
      intro cq hcq
      by_cases hm : target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq
      · simp only [hm, if_true]
        obtain ⟨t0, hext, hpt, -⟩ := intro_hit_facts hs hg0 hW hcq hm
        have hsz := extract_sz_le hs hgc hWc hwc cq hcq t0 hext
        have hR := realIntro_at hΔ B hg0 hw hpt htg hsz hcM hvM hbagM
          (by have := hBm (Zc M k ^ pRI) (by rw [hsize]; omega); exact this)
        have := inCand_hit hΔ B x k v M c target cq hg0 hw hcq htg hvM hbagM hm t0 hext
          (c.size ^ 2 * Wx M k) (Zc M k ^ pRI) (hIH cq hcq) hR
          (by have := hBm (cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI) (by rw [hsize]; omega); exact this)
        rw [hext, Option.bind_some]
        exact this
      · simp only [hm, if_false]
        exact inCand_miss hΔ B x k v M c target cq hg0 hw hcq htg hvM hbagM hm
          (by have := hBm (cInC M k) (by rw [hsize]; omega); exact this)
    have hnone : ∀ cq ∈ tables (adjOfWord x) k c,
        (if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          (extract (adjOfWord x) k c cq).bind
            (fun t => realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t target) else none) = none →
        (if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI else cInC M k) ≤ cInC M k := by
      intro cq hcq hnn
      by_cases hm : target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq
      · exfalso
        obtain ⟨t0, hext, -, hsome⟩ := intro_hit_facts hs hg0 hW hcq hm
        simp only [hm, if_true, hext, Option.bind_some] at hnn
        simp [hnn] at hsome
      · simp [hm]
    have hsome : ∀ cq ∈ tables (adjOfWord x) k c,
        ((if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          (extract (adjOfWord x) k c cq).bind
            (fun t => realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t target) else none)).isSome = true →
        (if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI else cInC M k) ≤
          cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI := by
      intro cq hcq _
      by_cases hm : target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq
      · simp only [hm, if_true, le_refl]
      · simp only [hm, if_false]; omega
    have hfind := findSome_first_runs hΔ.e4.l4 B fInCand
      (toVal ((k + 1, v, nbrs (adjOfWord x) v c.bag), x, k, c, c.bag, target))
      (fun cq => if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          (extract (adjOfWord x) k c cq).bind
            (fun t => realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t target) else none)
      (fun cq => if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI else cInC M k)
      (tables (adjOfWord x) k c) (cInC M k) (cInC M k + c.size ^ 2 * Wx M k + Zc M k ^ pRI) hf hnone hsome
      (by omega)
    have e : extract (adjOfWord x) k (NT.intro v c) target = (tables (adjOfWord x) k c).findSome?
        (fun cq => if target ∈ introC (k + 1) v (nbrs (adjOfWord x) v c.bag) cq then
          (extract (adjOfWord x) k c cq).bind
            (fun t => realIntro (k + 1) v (nbrs (adjOfWord x) v c.bag) c.bag t target) else none) := rfl
    rw [e]
    refine intro_ext_asm hΔ B x k v c target _ _ _ _ _ _ _ _ hB1000 (k1_of_hk hk) hT hbag hnb hfind ?_
    have h1 : 24 * (tables (adjOfWord x) k c).length ≤ 24 * Nt k := by omega
    have h2 : (tables (adjOfWord x) k c).length * cInC M k ≤ Nt k * cInC M k := Nat.mul_le_mul_right _ hTlen
    have h3 : 60 * sz c ^ 2 ≤ 60 * M ^ 2 := E4.sz_sq_le hsc
    have h4 := E4.nbrs_cost_le (c := c.bag.card) (X := k + 2) (L := x.length) (M := M) hcard hxM
    unfold Gi at hAlg
    rw [hsize]
    omega

end E6b

end Lax689794Proofs.Fun

end

end SourceModule74

-- Lax689794Proofs.Fun.Final
section SourceModule88

/-! ### `Lax689794Proofs.Fun.E6bFinal` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000

namespace Lax689794Proofs.Fun

namespace E6b

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees CT

open E4 (adjOfWord nOfWord ntOk)

section top

variable {Δ' : ℕ → Option Tm} (hΔ : Ext6 Δ')

include hΔ

/-- `extractFirst`: the extraction step of `improveC` (`tables` once, then `extract` of its first entry) -/
theorem verified_extractFirst_runs (B : ℕ) (x : List ℕ) (k : ℕ) (nt : NT) (M : ℕ) (hxM : x.length ≤ M)
    (hsM : sz nt ≤ M) (hmM : mx nt ≤ M) (hok : ExtOk x k nt)
    (hn : (nOfWord x) ^ 2 < B) (hk : k + 2 < B)
    (hB : (nt.size * E4.cnode M k + nt.size ^ 2 * Wx M k + 30 + 2) ^ 2 < B) :
    Runs Δ' B fExtractFirst [toVal x, toVal k, toVal nt] (toVal (extractFirst (adjOfWord x) k nt))
      (nt.size * E4.cnode M k + nt.size ^ 2 * Wx M k + 30) := by
  obtain ⟨⟨hg, hw⟩, W, hs, hW⟩ := hok
  have hB1 : (nt.size ^ 2 * Wx M k + 2) ^ 2 < B := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB
  have hBt : (nt.size * E4.cnode M k + 2) ^ 2 < B := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hB
  have hB1000 : 1000 < B := hB_of_sq M k _ (size_pos nt) hB1
  have hT := E4.tables_runs hΔ.e4 B x k M hxM hn hk nt hg hw hsM hmM hBt
  unfold extractFirst
  rcases hcase : tables (adjOfWord x) k nt with _ | ⟨c, T'⟩
  · rw [hcase] at hT
    refine Runs.mk (hΔ.e6 _ _ Δ_extractFirst) ?_
    simp only [toVal_nil, toVal_none]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs2883_1 ?hrun2883_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · omega
  · have hc : c ∈ tables (adjOfWord x) k nt := by rw [hcase]; simp
    have hE := extract_runs hΔ B x k M hs hxM hn hk nt hg hW hw hsM hmM hB1 c hc
    rw [hcase] at hT
    refine Runs.mk (hΔ.e6 _ _ Δ_extractFirst) ?_
    simp only [toVal_cons]
    apply EvLe.mono
    · (apply EvLe.letE; apply Runs.evle ?hargs3174_1 ?hrun3174_1; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
       (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.iteF;
       apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
       apply Runs.evle ?hargs3174_19 ?hrun3174_19; (on_goal 4 => apply EvLL.cons);
       (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
       (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
       (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
       (on_goal 7 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
       (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
    · omega

end top

end E6b

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6bAssembly` -/

/-!
# the worked assembly with E1 + E2 + E3 + E4 + E5 + E6b — `extract` in the union table

`asm6Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl ∪ e5Tbl ∪ e6bTbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`,
`448 … 535`, `704 … 710`), `asm6Δ = layerΔ Lib.Δ 128 asm6Tbl`.

**How the assembler references the table.**  It needs, for its own table `T` (e.g. the union that also contains E6a's
`640 … 703`), the four inclusions `E3.asmTbl ⊑ T`, `E4.e4Tbl ⊑ T`, `E5Tbl.e5Tbl ⊑ T`, `E6b.e6bTbl ⊑ T`; then
`Ext6.of_tbl … : Ext6 (layerΔ Lib.Δ 128 T)` and every theorem of `E6bFinal` (`embeds_extract`, `E_extract`,
`extractFirst_runs`) applies to `Δ' := layerΔ Lib.Δ 128 T`.  The entry points are `fExtractUn = 709` (packed argument) and
`fExtract = 704`, `fExtractFirst = 710`.
-/

/-! ### `Lax689794Proofs.Fun.E6aDefs` -/

/-!
# the table `e6aTbl` (ids `640 … 703`) — `compress`, `niceOf`, `NT.addEverywhere`, `NT.encode` as F-functions

The functions use only the library (`Lib.Δ`); `e6aΔ = layerΔ Lib.Δ 128 e6aTbl` and every theorem is stated for an arbitrary
`Δ'` with `e6aΔ ⊑ Δ'`.

| id | function | arguments |
|---|---|---|
| 640 `fFlatKids` | `flatKids` | `[X, L]` |
| 641 `fCompress` | `compress` | `[t]` |
| 642 `fCompressC` | `compress` (`map` callee) | `[ctx, t]` |
| 643 `fBagNT` | `NT.bag` | `[nt]` |
| 644 `fIntroMany` | `introMany` | `[l, t]` |
| 645 `fForgetMany` | `forgetMany` | `[l, t]` |
| 646 `fConv` | `conv` | `[X, t]` |
| 647 `fConvNice` | `conv X (niceOf k)` (`map` callee) | `[X, k]` |
| 648 `fJoinFold` | `ts.foldl NT.join t` | `[ts, t]` |
| 649 `fNiceOf` | `niceOf` | `[t]` |
| 650 `fAddEv` | `NT.addEverywhere` | `[v, nt]` |
| 651 `fAddEvP` | `NT.addEverywhere` (tuple argument) | `[(v, nt)]` |
| 652 `fRecs` | `NT.recs` | `[b, nt]` |
| 653 `fTriple` | `[r.1, r.2.1, r.2.2]` (`flatMap` callee) | `[ctx, r]` |
| 654 `fEncode` | `NT.encode` | `[nt]` |
-/

/-! ### `Lax689794Proofs.Fun.E6aCompress` -/

/-!
# `compress` (with `flatKids`)

* `flatKids_runs` : cost `100 (s+1) · sz L` for `sz X ≤ s`;
* `compress_runs` : cost `200 (s+1)² · wt t` (`wt t = 2 size t − 1`) for `sz t ≤ s`;
* `embeds_compress` : `Embeds … fCompress … compress (400 (sz t + sz (compress t) + 1)³)`.
-/

/-! ## sizes -/

/-! ## the potential `wt t = 2 · size t − 1` -/

/-! ## `flatKids` -/

/-! ### `Lax689794Proofs.Fun.E6aNice` -/

/-!
# the building blocks of `niceOf` — `NT.bag`, `introMany`, `forgetMany`, `conv`, the join fold
-/

/-! ### `Lax689794Proofs.Fun.E6aEnc` -/

/-! ### `Lax689794Proofs.Fun.E6aTop` -/

/-!
# `Embeds` for `niceOf`
-/

/-! ### `Lax689794Proofs.Fun.E6aTbl` -/

/-!
# the assembly interface and a worked union table E1 + E2 + E3 + E5 + E6a

**How the assembler references the table.**  `E6a.e6aTbl : ℕ → Option Tm` (ids `640 … 654`, all `≥ 128`).  Let `T` be the
assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `E6a.e6aTbl ⊑ T` then `E6a.e6aΔ ⊑ layerΔ Lib.Δ 128 T`
(`ext_asm`) and every theorem of E6a (stated for an arbitrary `Δ'` with `hΔ : e6aΔ ⊑ Δ'`) applies to `Δ' := layerΔ Lib.Δ 128 T`.
Disjointness with another table is `e6aTbl_range` (`640 ≤ f < 655`).  The E6a functions call **only** the library
(no E1–E5 function), so no `Ext5/ExtJ/ExtIP`-style hypotheses are needed.

The worked example is `asm6Tbl = asm5Tbl ∪ e6aTbl` (`asm5Tbl` of `E5Inst` = E1 ∪ E2 ∪ E3 ∪ E5).
-/

/-! ### `Lax689794Proofs.Fun.A1Defs` -/

/-!
# the top-level table `a1Tbl` (ids `768 … 799`) and the final union table

| id | function | arguments |
|---|---|---|
| 768 `fImproveC` | `improveC (adjOfWord x) k nt` (an `Option NT`) | `[x, k, nt]` |
| 769 `fLoop` | `loopC (adjOfWord x) k j m t` for `j + m = n` (the round loop; `m = n - j` is decided by `j = n`) | `[x, k, n, j, t]` |
| 770 `fMain` | `outWord x` | `[x]` |

`finalTbl = (E1–E6b) ∪ e6aTbl ∪ a1Tbl`, `finalΔ = layerΔ Lib.Δ 128 finalTbl`.
-/

/-! ## the union table -/

/-! ### `Lax689794Proofs.Fun.A1Imp` -/

/-!
# `improveC` as an F-function

`improveC adj k nt = (extractFirst adj k nt).map (niceOf ∘ compress)` and the run of `fImproveC` on the input
`(x, k, nt)`; cost `cIC M k` for every `M ≥ |x|, sz nt, mx nt`.

Preconditions: `ExtOk x k nt` (Good, width `k + 1`, `adjOfWord x` symmetric on a set containing the vertices of `nt`).
-/

/-! ### `Lax689794Proofs.Fun.A1Loop` -/

/-!
# the round loop

`loopC adj k j m t` runs the `m` rounds `j, j+1, …, j+m-1` from the nice tree `t` (of `range j`);
`decomposeC adj k (j + m) = loopC adj k j m t` when `decomposeC adj k j = some t`.

`loop_runs`: for `j + m = n` the F-function `fLoop` evaluates `[x, k, n, j, t]` to `loopC …`
within `m · cRound M k + 10` steps.  The per-round preconditions come from the math layer:
* `addEverywhere_isNiceTD` (round `j`: `range j ↦ range (j+1)`, width `k ↦ k+1`, needs `j ∉ range j`);
* `good_of_isNiceTD`, `IsNiceTD.2.2` (Width) ⇒ `ntOk`; `symmOn` on `range n` and `under = range (j+1) ⊆ range n` ⇒ `ExtOk`;
* `size_addEverywhere_le`, `sz_nt_le_size`, the invariant `size ≤ (j+2)²` (`improveC_correct`) ⇒ `sz a ≤ M`;
* `mx_nt_le_of_wf` (`Wf` from `IsNiceTD`, vertices `< n`) ⇒ `mx a ≤ n + 3`.
-/

/-! ## the math side -/

/-! ## the run -/

/-! ### `Lax689794Proofs.Fun.A2Stmt` -/

/-!
# The shared statement between the assembly A1 and the concept statements A2/A3

`DecompRun` is what the top-level functional program must deliver (A1 proves it); the two concept statements
`niceDecomposition_computable` and `improveDecomposition` are derived from it through the compiler
(`Load.compile_computes`) by A2 and A3 without looking at the program.
-/

/-! ### `Lax689794Proofs.Fun.A1Main` -/

/-!
# the entry `fMain`

`fMain [x] = outWord x` : read `n = x[0]`, `k = x[n²+1]`, run the `n` rounds from the empty tree, print `1 :: encode t` or `[0]`.
The correctness of the output (`outWord`) is *by definition* the value of `decomposeC` (the math layer proves that this
is a nice decomposition); this file only proves that the machine computes that value.
-/

/-! ### `Lax689794Proofs.Fun.A1Arith` -/

/-!
# the arithmetic of the total cost

All constants are treated symbolically: `C = 2^E` with `E` an arbitrary natural `≥ 829723`; nothing is ever evaluated.

* `cIC_le`    : `cIC M k ≤ 2^33 · (M+2)^62 · 2^(103680 (k+2)^3)`;
* `cMain_le`  : for `M = 8 (|x|+1)²`, `|x| = n² + 2`: `cMain n |x| M k + 3 ≤ K x` with `K x = C · 2^(C k³) · (|x|+1)^C`.
-/

/-! ### `Lax689794Proofs.Fun.A1Final` -/

/-!
# `decompose_run : A2.DecompRun`

The table `finalΔ` (ids `< 800`, `A1Defs`), the entry `fMain = 770` and `C = 2^E` (`E` an abstract natural `≥ 829723`).
For `x = g ++ [k]` with `g` the word of a graph on `Fin n`: `|x| = n² + 2`, `x[0] = n`, `x[n²+1] = k`, the adjacency read
off the word is the graph's (symmetric on `range n`), and `main_runs` (A1Main) with `M = 8 (|x|+1)²`, `Mv = maxEntry x + 3`
gives the run within `cMain`, which `cMain_le` (A1Arith) bounds by `K x - 3`.
-/

/-! ## the admissible inputs -/

/-! ## the theorem -/

/-! ### `Lax689794Proofs.Fun.A2Corr` -/

/-!
# correctness and arithmetic for `niceDecomposition_computable`

* `outWord_correct`  : the output word of the exact algorithm (`decomposeC`) on `g ++ [k]` is `[0]` when the graph has no tree
  decomposition of width `k` and `1 :: D` with `NiceDecomposition G k D` otherwise (`Wrap/ImproveC.decomposeC_words_final`);
* `kw_graphK`, `fmtLen_graphK` : the format facts about `x = g ++ [k]`;
* `guard_mono`, `time_arith` : the constant chase between the compiler's guard/time (`c₀`, `κ`) and the concept's (`c`).
-/

/-! ### `Lax689794Proofs.Fun.A3Defs` -/

/-!
# the statement `ImproveRun` (the analogue of `A2.DecompRun` for the improvement stage)

The input word of `improveDecomposition` is `x = g ++ [k, l] ++ D` (`g = n :: n²` entries, `D = d :: 3d` entries); it is read off
`x` by the header `n = x[0]`: `k = x[n²+1]`, `l = x[n²+2]`, `D = drop (n²+3) x`.

* `outWord1 x` = `1 :: D` when `l ≤ k` (the decomposition already has width `≤ k`), else `outWord (g ++ [k])`;
* `D1`  : the structurally admissible inputs (a graph word, `k`, `l`, and a word `D` whose length is `1 + 3 · D[0]`);
* `pC1 C` : the cost parameters of the top-level run, `K x = (C + 100) · 2^(C·l³) · (|x|+1)^C`, `l` = the parameter entry.
-/

/-! ### `Lax689794Proofs.Fun.A3Disp` -/

/-!
# the dispatcher term

The table `Δ` delivered by `DecompRun` is abstract (it need not contain the library), so the dispatcher brings its own `take`, `drop`
at fresh ids (`tk`, `dr`), copies of `Lib1.takeTm/dropTm` with the recursive id replaced.

`dispTm tk dr mn` (environment `[x]`):

    n := x[0];  m := n·n + 1;  r := drop m x   (= k :: l :: D);
    if k < l then mn (take (m+1) x) else 1 :: D          (D = tail (tail r))
-/

/-! ### `Lax689794Proofs.Fun.A3Facts` -/

/-!
# the words `x = g ++ [k, l] ++ D`, the output word, and the numeric facts

`facts_*` read `n, k, l, D, g ++ [k]` off `x`; `outWord1_eq` evaluates `outWord1`; `maxEntry_*` and the `Kx`-monotonicity lemmas
compare the two runs (`Bx (pC C) graphK y` of the exact algorithm against `Bx (pC1 C) graphKLD x` of the dispatcher).
-/

/-! ### maximal entries -/

/-! ### `Lax689794Proofs.Fun.A3Run` -/

/-!
# `improveRun_of` — the dispatcher over the exact algorithm's table

`extΔ Δ N main` adds three functions at the fresh ids `N` (dispatcher), `N + 1` (take), `N + 2` (drop) to the table of `DecompRun`
(ids `< N`), and `improveRun_of h : ImproveRun` runs the dispatcher: for `l ≤ k` it answers `1 :: D`, otherwise it calls the
old `main` on the prefix `g ++ [k]` (`take (n² + 2) x`), weakened to the larger tag bound `Bx (pC1 C) graphKLD x`.
-/

/-! ### `Lax689794Proofs.Fun.A2Main` -/

/-!
# `niceDecomposition_computable` from `DecompRun`

`niceDecomposition_computable_of h` is the exact statement of the concept axiom
`Lax689794.Bodlaender.niceDecomposition_computable`, proved from the functional run `h : DecompRun` through the compiler
(`Load.compile_computes`): the program is the compiled one, the constant `c` dominates the compiler's constant `c₀` and
`10 κ (C + 1) + 1`, and the set of admissible inputs handed to the compiler is the singleton `{g ++ [k]}` (the concept's guard
is per input, the compiler's is per set).
-/

/-! ### `Lax689794Proofs.Fun.A3Main` -/

/-!
# `improveDecomposition` from `DecompRun`

* `NiceDecomposition.mono_width` : a nice decomposition of width `l ≤ k` is one of width `k`;
* `improveDecomposition_of h` : the exact statement of the concept axiom `Lax689794.BodlaenderKloks.improveDecomposition`, from
  `improveRun_of h` (the dispatcher) through the compiler `Load.compile_computes` with the format `graphKLD` (parameter entry `l`).

-/

/-! ### `Lax689794Proofs.Fun.Final` -/

/-!
# The two concept statements, proved

`niceDecomposition_computable` (Bodlaender–Kloks, a nice tree decomposition of width at most `k` in time
`c·2^(c·k³)·(|g|+2)^c`) and `improveDecomposition` (Bodlaender–Kloks' improvement step, in time
`c·2^(c·ℓ³)·(|input|+2)^c`), from the exact algorithm.

The algorithm is the vertex-by-vertex wrapper `decomposeC` around Bodlaender–Kloks' dynamic programming over
characteristics of partial decompositions (typical sequences, normal form, introduce/forget/join, extraction of a decomposition
from a table entry).  Its correctness is `Wrap/ImproveC` and `Chars/*`; its running time is obtained by running the
Lean functions themselves on a verified virtual machine for a first-order functional fragment (`Fun/*`), compiled to a word RAM
program by the archive's verified pipeline; the cost analysis is in `Fun/E*` and `Fun/A1*`, the concept-level transfer in `Fun/A2*`, `Fun/A3*`.
-/

end SourceModule88


theorem solution : type_of% @Lax689794Proofs.Fun.E6b.verified_extractFirst_runs := @Lax689794Proofs.Fun.E6b.verified_extractFirst_runs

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
