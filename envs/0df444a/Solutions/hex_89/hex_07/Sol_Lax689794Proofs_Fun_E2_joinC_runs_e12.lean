-- Prove2me | solution 1 for Lax689794Proofs.Fun.E2.joinC_runs_e12
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:12:10.770231+00:00
-- url     : https://prove2.me/submissions/5e3d30ab-f3ab-4bd7-ab5c-896c849ff17d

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
import Theorems.hex_9e.hex_9b.Thm_Lax689794Proofs_Chars_length_le_of_nodup
import Theorems.hex_0a.hex_98.Thm_Lax689794Proofs_Seq_nf_length_le

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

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

-- Lax689794Proofs.Chars.Defs
section SourceModule7

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## the characteristic trees -/

namespace CT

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

theorem relabel_node (f : Finset ℕ → Finset ℕ) (S : Finset ℕ) (y : List ℕ) (ks : List CT) :
    relabel f (node S y ks) = node (f S) y (ks.map (relabel f)) := by
  simp [relabel, relabelL_eq_map]

theorem mem_vertsL {v : ℕ} {ks : List CT} : v ∈ vertsL ks ↔ ∃ k ∈ ks, v ∈ verts k := by
  induction ks with
  | nil => simp [vertsL]
  | cons k ks ih => simp [vertsL, ih]

theorem S_le_verts (k : CT) : k.S ⊆ verts k := by
  cases k; simp [S, verts]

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

theorem sortKids_ne_nil {S : Finset ℕ} {l : List CT} (h : l ≠ []) : sortKids S l ≠ [] := by
  intro e; apply h
  have := length_sortKids S l; rw [e] at this
  exact List.length_eq_zero_iff.1 this.symm

/-! ## normal forms and idempotence -/

/-! ## `norm` keeps the vertices and the root label -/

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

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## induction on `AR` -/

/-! ## `charF` -/

mutual
/-- The characteristic read off an analysis, with sizes `f (bag)` along the chains. -/
def AR.charF (f : Finset ℕ → ℕ) : AR → CT
  | .run S c ks => CT.node S (typical (c.map (fun n => f n.bag))) (AR.charFL f ks)
def AR.charFL (f : Finset ℕ → ℕ) : List AR → List CT
  | [] => []
  | k :: ks => AR.charF f k :: AR.charFL f ks
end

/-! ## the sorting commutes with `charF` -/

/-! ## the case analysis of `analyzeNode` -/

end Lax689794Proofs.Chars

end SourceModule13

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

/-- The typical sequences of the ring sum, as a computable finite set. -/
def ringTyp (a b : List ℕ) : Finset (List ℕ) := (pathSums a b).image typical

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

/-! ## the join of one analysis -/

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

/-! ## `char_join_dom` -/

/-! ## `joinC_mono` -/

end Lax689794Proofs.Chars

end SourceModule21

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

/-- The typical sequences over `{0, …, L}` are exactly the `τ a`, `a ≠ []` over `{0, …, L}`. -/
theorem mem_typicalSeqs_iff_exists {L : ℕ} {l : List ℕ} :
    l ∈ typicalSeqs L ↔ ∃ a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, x ≤ L) ∧ typical a = l := by
  rw [mem_typicalSeqs]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨l, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, rfl⟩
    exact ⟨typical_ne_nil h1, (typical_upper_iff a L).2 h2, typical_typical a⟩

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

/-! ## bracket words of characteristics -/

namespace CT

/-! ## the alphabet -/

theorem Good.typical_eq {B S : Finset ℕ} {y : List ℕ} {ks : List CT} (h : Good B (.node S y ks)) :
    typical y = y := by
  unfold Good at h; exact h.2.1

/-! ## the numeric bound -/

end CT

/-! ## the theorems -/

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.CountTables` -/

/-!
# Counting characteristics (3): table sizes and the closed form of `charBound`

* `charBound_le : charBound (l+1) (k+1) ≤ 2^(720 l³)` for `k < l`, `1 ≤ l` (the exponent is
  `16 (l+2)² (l+k+4) ≤ 16 · 9 l² · 5 l`);
* `tables_length_le`, `tables_length_le_of_width`: every table has at most `charBound (l+1) (k+1)` entries, because it is
  duplicate-free and consists of well-formed characteristics.  The latter fact (`tables_wf`, preservation of `CT.Wf` by
  `forgetC`/`joinC`/`introC`) is proved elsewhere; here it is the explicit hypothesis `TablesWf`.
-/

/-! ## `charBound` -/

/-! ## tables -/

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

/-- The clauses of `Conn (node S y ks)`. -/
def KidsConn (S : Finset ℕ) (ks : List CT) : Prop :=
  ConnL ks ∧ (∀ k ∈ ks, ∀ v ∈ S, v ∈ verts k → v ∈ k.S) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ S)

/-! ## forgetting a vertex -/

/-! ## collapse -/

/-! ## survivors have distinct keys -/

/-- Sorting a list with pairwise distinct keys gives strictly increasing keys. -/
theorem sortKids_strict {S : Finset ℕ} {F : List CT} (h : F.Pairwise (fun a b => key S a ≠ key S b)) :
    (sortKids S F).Pairwise (fun a b => key S a < key S b) := by
  have h1 : (sortKids S F).Pairwise (fun a b => key S a ≠ key S b) :=
    ((sortKids_perm S F).pairwise_iff (fun {x y} hxy => Ne.symm hxy)).2 h
  have h2 := sortKids_pairwise S F
  have := h1.and h2
  exact this.imp (fun ⟨a, b⟩ => lt_of_le_of_ne b a)

/-! ## `norm` preserves `Conn` -/

end CT

end Lax689794Proofs.Chars

end SourceModule25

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

end CT

end Lax689794Proofs.Chars

end SourceModule28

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

@[simp] theorem toVal_bool (b : Bool) : toVal b = Val.nat (if b then 1 else 0) := by rfl

@[simp] theorem toVal_true : toVal true = Val.nat 1 := by rfl

@[simp] theorem toVal_false : toVal false = Val.nat 0 := by rfl

@[simp] theorem toVal_nil : toVal ([] : List α) = Val.nat 0 := by rfl

@[simp] theorem toVal_cons (a : α) (l : List α) : toVal (a :: l) = Val.cons (toVal a) (toVal l) := by rfl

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

theorem sz_finset (S : Finset ℕ) : sz S = 2 * S.card + 1 := by
  have : sz S = sz (S.sort (· ≤ ·)) := rfl
  rw [this, sz_list_nat, Finset.length_sort]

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

theorem Δ_length : Δ fLength = some lengthTm := rfl

theorem Δ_map : Δ fMap = some mapTm := rfl

theorem Δ_filter : Δ fFilter = some filterTm := rfl

theorem Δ_flatMap : Δ fFlatMap = some flatMapTm := rfl

theorem Δ_all : Δ fAll = some allTm := rfl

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

theorem length_runs (xs : List α) (hB : 8 * xs.length + 8 < B) :
    Runs Δ' B fLength [toVal xs] (toVal xs.length) (8 * xs.length + 5) := by
  induction xs with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a xs ih =>
    simp only [List.length_cons] at hB
    have ih := ih (by omega)
    refine Runs.mk (hΔ _ _ Δ_length) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.add;
       apply Runs.evle ?hargs6600_7 ?hrun6600_7; (on_goal 5 => apply EvLL.cons);
       (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
       (on_goal 5 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
       apply EvLe.lit; omega; rfl; omega; rfl)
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

theorem all_runs (fid : ℕ) (ctx : Val) (p : α → Bool) (cf : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (p a)) (cf a)) (hB : 1 < B) :
    Runs Δ' B fAll [.nat fid, ctx, toVal l] (toVal (l.all p)) (24 * l.length + 6 + (l.map cf).sum) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_all) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons a l ih =>
    have ih := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have h1 := hf a (List.mem_cons_self ..)
    refine Runs.mk (hΔ _ _ Δ_all) ?_
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp
    · simp only [hp] at h1
      simp only [List.all_cons, hp, Bool.true_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle_v ?hft11459_7 ?hargs11459_7 ?hrun11459_7;
         (on_goal 7 => apply EvLe.var); (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply Runs.evle ?hargs11459_20 ?hrun11459_20;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.var);
         (on_goal 3 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp; omega
    · simp only [hp] at h1
      simp only [List.all_cons, hp, Bool.false_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle_v ?hft11591_7 ?hargs11591_7 ?hrun11591_7;
         (on_goal 7 => apply EvLe.var); (on_goal 6 => rfl); (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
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

/-! ### the list-level functions (same recursion as the F bodies) -/

/-! ### the `Finset` operations -/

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

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ) {α β : Type} [ToVal α] [ToVal β]

include hΔ

theorem card_runs (S : Finset ℕ) (hB : 8 * S.card + 8 < B) :
    Runs Δ' B Lib1.fLength [toVal S] (toVal S.card) (8 * S.card + 5) := by
  have h := Lib1.length_runs (Ext.trans ext1 hΔ) B (S.sort (· ≤ ·)) (by rw [Finset.length_sort]; exact hB)
  rw [Finset.length_sort] at h
  exact h

end proofs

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

theorem extLib : Lib.Δ ⊑ Δ := Ext.layer tbl (fun f b h => Lib.Δ_lt h)

theorem Δ_inR : Δ fInR = some inRTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fInR by decide)]; rfl

theorem Δ_allInR : Δ fAllInR = some allInRTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fAllInR by decide)]; rfl

theorem Δ_cut : Δ fCut = some cutTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fCut by decide)]; rfl

theorem Δ_push : Δ fPush = some pushTm := by simp [Δ, layerΔ_ge tbl (show 128 ≤ fPush by decide)]; rfl

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem inR_runs (hB : 1 < B) (z x y : ℕ) :
    Runs Δ' B fInR [toVal z, toVal x, toVal y] (toVal (decide (InR z x y))) 40 := by
  refine Runs.mk (hΔ _ _ Δ_inR) ?_
  by_cases hxy : x < y <;> by_cases h1 : z < x <;> by_cases h2 : y < z <;>
    by_cases h3 : z < y <;> by_cases h4 : x < z <;>
    rcases (by tauto : InR z x y ∨ ¬ InR z x y) with hI | hI <;>
    first
    | (exfalso; omega)
    | (exfalso; unfold InR at hI; omega)
    | (simp only [hI, decide_true, decide_false]
       apply EvLe.mono
       · (first
          | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.lit; omega; rfl) <;> assumption)
          | ((apply EvLe.iteT; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl;
               rfl; simp [ * ]) <;> assumption)
          | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteT; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt);
               (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl;
               rfl; simp [ * ]) <;> assumption)
          | ((apply EvLe.iteF; apply EvLe.lt; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl;
               rfl; simp [ * ]; apply EvLe.iteF; apply EvLe.sub; apply EvLe.lit;
               (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
               (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; rfl; simp [ * ];
               apply EvLe.lit; omega; rfl) <;> assumption))
       · omega)

theorem allInR_runs (hB : 1 < B) (x y : ℕ) (l : List ℕ) :
    Runs Δ' B fAllInR [toVal l, toVal x, toVal y] (toVal (l.all (fun z => decide (InR z x y))))
      (60 * l.length + 6) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_allInR) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons z l ih =>
    have h1 := inR_runs hΔ B hB z x y
    refine Runs.mk (hΔ _ _ Δ_allInR) ?_
    by_cases hz : InR z x y
    · simp only [hz, decide_true] at h1
      simp only [List.all_cons, hz, decide_true, Bool.true_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs5489_7 ?hrun5489_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
         apply Runs.evle ?hargs5489_21 ?hrun5489_21; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]; omega
    · simp only [hz, decide_false] at h1
      simp only [List.all_cons, hz, decide_false, Bool.false_and]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs5673_7 ?hrun5673_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.var);
         (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
      · simp only [List.length_cons]; omega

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

theorem cut_runs (hB : 1 < B) (y : ℕ) (t : List ℕ) :
    Runs Δ' B fCut [toVal t, toVal y] (toVal (cut t y)) (60 * (t.length + 1) ^ 2) := by
  induction t with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_cut) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [cut]
  | cons x t ih =>
    have h1 := allInR_runs hΔ B hB x y t
    refine Runs.mk (hΔ _ _ Δ_cut) ?_
    by_cases hall : ∀ z ∈ t, InR z x y
    · have hall' : t.all (fun z => decide (InR z x y)) = true := by simpa using hall
      simp only [hall'] at h1
      by_cases hc : t = [] ∧ x = y
      · obtain ⟨rfl, rfl⟩ := hc
        have hcut : cut [x] x = [] := by simp [cut]
        rw [hcut]
        apply EvLe.mono
        · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
           apply Runs.evle ?hargs6700_7 ?hrun6700_7; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
           (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); simp;
           apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl; rfl;
           simp; apply EvLe.iteT; apply EvLe.eq; apply EvLe.fst; apply EvLe.var;
           (on_goal 3 => apply EvLe.var); rfl; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
        · simp
      · have hc' : ¬ (t = [] ∧ x = y) := hc
        have hcut : cut (x :: t) y = [x] := by
          simp only [cut]; rw [if_pos hall, if_neg hc']
        rw [hcut]
        by_cases ht : t = []
        · subst ht
          have hxy : ¬ x = y := fun h => hc ⟨rfl, h⟩
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply Runs.evle ?hargs7031_7 ?hrun7031_7; (on_goal 5 => apply EvLL.cons);
             (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
             (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
             (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
             (on_goal 3 => assumption); simp; apply EvLe.iteT; apply EvLe.isNatT;
             apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
             apply EvLe.eq; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.var);
             rfl; rfl; rfl; simp [ * ]; apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
             (on_goal 3 => apply EvLe.lit); rfl; omega; rfl)
          · simp
        · obtain ⟨w, t', rfl⟩ := List.exists_cons_of_ne_nil ht
          apply EvLe.mono
          · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
             apply Runs.evle ?hargs7156_7 ?hrun7156_7; (on_goal 5 => apply EvLL.cons);
             (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
             (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
             (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
             (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil);
             (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
             (on_goal 3 => assumption); simp; apply EvLe.iteF; apply EvLe.isNatF;
             apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl; apply EvLe.cons;
             apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.lit); rfl; omega;
             rfl)
          · simp only [List.length_cons]; nlinarith [Nat.zero_le t'.length]
    · have hall' : t.all (fun z => decide (InR z x y)) = false := by
        simpa using hall
      simp only [hall'] at h1
      have hcut : cut (x :: t) y = x :: cut t y := by
        simp only [cut]; rw [if_neg hall]
      rw [hcut]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs7501_7 ?hrun7501_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption); rfl;
         apply EvLe.cons; apply EvLe.fst; apply EvLe.var;
         (on_goal 3 => apply Runs.evle ?hargs7501_25 ?hrun7501_25);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le t.length]

theorem ext1' : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans extLib hΔ)

theorem push_runs (hB : 1 < B) (y : ℕ) (t : List ℕ) :
    Runs Δ' B fPush [toVal t, toVal y] (toVal (push t y)) (80 * (t.length + 1) ^ 2) := by
  have h1 := cut_runs hΔ B hB y t
  have h2 := append_runs (ext1' hΔ) B (cut t y) [y]
  have hl := length_cut_le t y
  refine Runs.mk (hΔ _ _ Δ_push) ?_
  show EvLe Δ' B _ pushTm (toVal (cut t y ++ [y])) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs8042_0 ?hrun8042_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs8042_2 ?hrun8042_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var);
     (on_goal 6 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons); (on_goal 2 => apply EvLe.cons);
     (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLe.lit); (on_goal 7 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · nlinarith [Nat.zero_le t.length]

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

/-! ## list-length helpers -/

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

theorem cbound_add (b k m₁ m₂ : ℕ) : cbound b k (m₁ + m₂) = cbound b k m₁ * cbound b k m₂ := by
  unfold cbound
  rw [← pow_add]
  congr 1
  ring

theorem joinC_length_le_good {B : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : Good B a) (hb : Good B b) :
    (joinC kmax a b).length ≤ cbound B.card kmax (count a) := by
  refine length_le_of_nodup (joinC_nodup kmax a b) ?_
  intro c hc
  obtain ⟨g, -, m, -⟩ := joinC_aux B kmax a b c ha hb hc
  exact ⟨g, m, (joinC_count kmax a b c hc).le⟩

theorem joinKids_length_le_good {B : Finset ℕ} {kmax : ℕ} : ∀ (ks ks' : List CT), GoodL B ks → GoodL B ks' →
    (joinKids kmax ks ks').length ≤ cbound B.card kmax (countL ks)
  | [], [], _, _ => by simp [joinKids, cbound, countL]
  | [], _ :: _, _, _ => by simp [joinKids]
  | _ :: _, [], _, _ => by simp [joinKids]
  | k :: ks, k' :: ks', ha, hb => by
    simp only [joinKids]
    have h1 := joinC_length_le_good (kmax := kmax) ha.1 hb.1
    have h2 := joinKids_length_le_good (kmax := kmax) ks ks' ha.2 hb.2
    have h3 : ((joinC kmax k k').flatMap (fun c => (joinKids kmax ks ks').map (c :: ·))).length =
        (joinC kmax k k').length * (joinKids kmax ks ks').length := by
      refine length_flatMap_eq ?_
      intro c _
      simp
    rw [h3, countL, cbound_add]
    exact Nat.mul_le_mul h1 h2

end CT

end Lax689794Proofs.Chars

end SourceModule53

-- Lax689794Proofs.Size.Lattice
section SourceModule54

/-!
# Size bounds (P1), part 5: the lattice dynamic programme of `joinC`

Every cell of the lattice DP (`Cell a b i j C`) holds at most `4^(L+1)` states, where `L` bounds the entries of the ring
sums (`L = L₁ + L₂` for entries `≤ L₁`, `≤ L₂`): the states of a cell have pairwise distinct `τ`-components, and these are
non-empty typical sequences over `{0..L}` (`card_typicalSeqs_le`).  Consequently `latticeStates`, `ringTypList` and the
list `ys` of `joinC` are at most `4^(L+1)` long (`L = 2 kmax` for `Good` inputs with `maxEntry ≤ kmax`).
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem getD_le_of_all {a : List ℕ} {L : ℕ} (h : ∀ x ∈ a, x ≤ L) (i : ℕ) : a.getD i 0 ≤ L := by
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem pathSum_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (P : List (ℕ × ℕ)) : ∀ x ∈ pathSum a b P, x ≤ L₁ + L₂ := by
  intro x hx
  unfold pathSum at hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact Nat.add_le_add (getD_le_of_all ha _) (getD_le_of_all hb _)

theorem card_typicalSeqs_le' (L : ℕ) : (typicalSeqs L).card ≤ 4 ^ (L + 1) := by
  have := card_typicalSeqs_le L
  rw [pow_succ]
  omega

/-- A duplicate-free (by first component) list of states, all typical over `{0..L}`, is short. -/
theorem states_length_le {C : List LState} {L : ℕ} (hnd : (C.map Prod.fst).Nodup)
    (h : ∀ s ∈ C, s.1 ∈ typicalSeqs L) : C.length ≤ 4 ^ (L + 1) := by
  have h1 : C.length = (C.map Prod.fst).length := (List.length_map _).symm
  have h2 : (C.map Prod.fst).length = (C.map Prod.fst).toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  have h3 : (C.map Prod.fst).toFinset ⊆ typicalSeqs L := by
    intro l hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hl)
    exact h s hs
  rw [h1, h2]
  exact le_trans (Finset.card_le_card h3) (card_typicalSeqs_le' L)

theorem cell_length_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : Cell a b i j C) : C.length ≤ 4 ^ (L₁ + L₂ + 1) := by
  refine states_length_le hC.2.2 ?_
  intro s hs
  obtain ⟨hp, he⟩ := hC.1 s hs
  rw [mem_typicalSeqs_iff_exists]
  refine ⟨pathSum a b s.2.reverse, ?_, pathSum_le ha hb _, he.symm⟩
  obtain ⟨h1, -, -⟩ := hp
  intro hnil
  have : s.2.reverse = [] := by
    unfold pathSum at hnil
    exact List.map_eq_nil_iff.1 hnil
  rw [this] at h1
  simp at h1

theorem latticeStates_length_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) :
    (latticeStates a b).length ≤ 4 ^ (L₁ + L₂ + 1) := by
  by_cases ha' : a = []
  · subst ha'; simp
  by_cases hb' : b = []
  · subst hb'; simp
  exact cell_length_le ha hb (latticeStates_cell ha' hb')

theorem ringTypList_length_le {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) :
    (ringTypList a b).length ≤ 4 ^ (L₁ + L₂ + 1) := by
  unfold ringTypList
  rw [List.length_map]
  exact latticeStates_length_le ha hb

/-- The list `ys` of `joinC` (deduplicated, shifted, filtered ring sums). -/
theorem joinYs_length_le {a b : List ℕ} {c kmax L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) :
    ((((ringTypList a b).map (fun d => d.map (· - c))).dedup).filter (fun d => d.all (· ≤ kmax))).length ≤
      4 ^ (L₁ + L₂ + 1) := by
  refine le_trans (List.length_filter_le _ _) (le_trans (List.dedup_sublist _).length_le ?_)
  rw [List.length_map]
  exact ringTypList_length_le ha hb

end Lax689794Proofs.Chars

end SourceModule54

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

theorem extLib : Lib.Δ ⊑ Δ := Ext.trans E1A.extLib extA

theorem Δ_hasKey : Δ fHasKey = some hasKeyTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fHasKey by decide)]; rfl

theorem Δ_dedupAux : Δ fDedupAux = some dedupAuxTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fDedupAux by decide)]; rfl

theorem Δ_dedupKey : Δ fDedupKey = some dedupKeyTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fDedupKey by decide)]; rfl

theorem Δ_mkState : Δ fMkState = some mkStateTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fMkState by decide)]; rfl

theorem Δ_cellOf : Δ fCellOf = some cellOfTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fCellOf by decide)]; rfl

theorem Δ_rowCells : Δ fRowCells = some rowCellsTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fRowCells by decide)]; rfl

theorem Δ_latRows : Δ fLatRows = some latRowsTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fLatRows by decide)]; rfl

theorem Δ_lastD : Δ fLastD = some lastDTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fLastD by decide)]; rfl

theorem Δ_latticeStates : Δ fLatticeStates = some latticeStatesTm := by
  simp [Δ, layerΔ_ge tbl (show 142 ≤ fLatticeStates by decide)]; rfl

theorem Δ_fstF : Δ fFstF = some fstFTm := by simp [Δ, layerΔ_ge tbl (show 142 ≤ fFstF by decide)]; rfl

theorem Δ_ringTypList : Δ fRingTypList = some ringTypListTm := by
  simp [Δ, layerΔ_ge tbl (show 142 ≤ fRingTypList by decide)]; rfl

/-- the size bounds carried by a state list of the lattice DP -/
def Good (N Lt : ℕ) (C : List LState) : Prop := C.length ≤ N ∧ ∀ s ∈ C, s.1.length ≤ Lt

theorem good_nil (N Lt : ℕ) : Good N Lt [] := ⟨by simp, by simp⟩

/-! ### the size bounds of the cells of the DP (from `Size/Lattice.lean`) -/

/-- number of states of a cell and length of the typical sequences, as bounds in `L₁ + L₂` -/
abbrev NB (L₁ L₂ : ℕ) : ℕ := 4 ^ (L₁ + L₂ + 1)

abbrev LB (L₁ L₂ : ℕ) : ℕ := 2 * (L₁ + L₂) + 1

theorem good_of_cell {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : Cell a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  refine ⟨cell_length_le ha hb hC, fun s hs => ?_⟩
  obtain ⟨-, he⟩ := hC.1 s hs
  rw [he]
  exact typical_length_le' (pathSum_le ha hb _)

theorem good_of_upOk {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : UpOk a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  cases i with
  | zero => rw [hC.1 rfl]; exact good_nil _ _
  | succ i' => exact good_of_cell ha hb (hC.2 i' rfl)

theorem good_of_leftOk {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : LeftOk a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  cases j with
  | zero => rw [hC.1 rfl]; exact good_nil _ _
  | succ j' => exact good_of_cell ha hb (hC.2 j' rfl)

theorem good_of_diagOk {a b : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂) {i j : ℕ}
    {C : List LState} (hC : DiagOk a b i j C) : Good (NB L₁ L₂) (LB L₁ L₂) C := by
  by_cases h0 : i = 0 ∧ j = 0
  · rw [hC.1 h0]
    refine ⟨?_, ?_⟩
    · simp only [List.length_singleton]; exact Nat.one_le_pow _ _ (by omega)
    · intro s hs; simp at hs; subst hs; simp
  · by_cases h1 : i = 0 ∨ j = 0
    · rw [hC.2.1 h1 h0]; exact good_nil _ _
    · push Not at h1
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact good_of_cell ha hb (hC.2.2 i' j' rfl rfl)

theorem ringArith (na nb N Lb : ℕ) :
    na * (nb * (500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 + 100) + 8 + 100) + 8 + 12 * nb + 8 + 30
      + (23 * N + 6) + 30 ≤ 6000 * (na + 1) * (nb + 1) * (N + 1) ^ 2 * (Lb + 2) ^ 2 := by
  set X := (N + 1) ^ 2 * (Lb + 2) ^ 2 with hX
  have hX4 : 4 ≤ X := by
    have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 4 ≤ (Lb + 2) ^ 2 := by
      have := Nat.pow_le_pow_left (show 2 ≤ Lb + 2 by omega) 2
      simpa using this
    rw [hX]; nlinarith
  have hNX : N ≤ X := by
    have h1 : N ≤ (N + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (Lb + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [hX]; nlinarith
  have hc : 500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 ≤ 4500 * X := by
    have : (3 * N + 1) ^ 2 ≤ 9 * (N + 1) ^ 2 := by nlinarith
    have h2 : (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 ≤ 9 * (N + 1) ^ 2 * (Lb + 2) ^ 2 := Nat.mul_le_mul_right _ this
    rw [hX]; nlinarith
  have e : 6000 * (na + 1) * (nb + 1) * (N + 1) ^ 2 * (Lb + 2) ^ 2 = 6000 * ((na + 1) * (nb + 1)) * X := by
    rw [hX]; ring
  rw [e]
  have h3a : nb * (500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 + 100) ≤ nb * (4500 * X + 100) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : na * (nb * (500 * (3 * N + 1) ^ 2 * (Lb + 2) ^ 2 + 100) + 8 + 100) ≤ na * (nb * (4500 * X + 100) + 108) :=
    Nat.mul_le_mul_left na (by omega)
  nlinarith [Nat.zero_le (na * nb), Nat.zero_le (na * nb * X), Nat.zero_le (na * X), Nat.zero_le (nb * X),
    Nat.zero_le na, Nat.zero_le nb, Nat.zero_le X, Nat.mul_le_mul_left na hX4, Nat.mul_le_mul_left nb hX4]

section proofs

variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)

include hΔ

theorem ext1' : Lib1.Δ ⊑ Δ' := Ext.trans Lib.ext1 (Ext.trans extLib hΔ)

theorem hasKey_runs (hB : 1 < B) (s : LState) (acc : List LState) :
    Runs Δ' B fHasKey [toVal acc, toVal s] (toVal (acc.any (fun t => decide (t.1 = s.1))))
      ((30 * sz s.1 + 30) * acc.length + 6) := by
  induction acc with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_hasKey) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons t acc ih =>
    refine Runs.mk (hΔ _ _ Δ_hasKey) ?_
    by_cases hts : t.1 = s.1
    · have h1 := Lib1.eqV_runs_typed (ext1' hΔ) B hB t.1 s.1 true (by simp [hts])
      simp only [List.any_cons, hts, decide_true, Bool.true_or]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply Runs.evle ?hargs19961_7 ?hrun19961_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); simp; apply EvLe.lit; omega; rfl)
      · have : min (sz t.1) (sz s.1) ≤ sz s.1 := min_le_right _ _
        simp only [List.length_cons]; nlinarith [Nat.zero_le acc.length]
    · have h1 := Lib1.eqV_runs_typed (ext1' hΔ) B hB t.1 s.1 false (by simp [hts])
      simp only [List.any_cons, hts, decide_false, Bool.false_or]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply Runs.evle ?hargs20285_7 ?hrun20285_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.fst);
         (on_goal 3 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl; apply Runs.evle ?hargs20285_20 ?hrun20285_20;
         (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.snd);
         (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · have : min (sz t.1) (sz s.1) ≤ sz s.1 := min_le_right _ _
        simp only [List.length_cons]; nlinarith [Nat.zero_le acc.length]

theorem dedupAux_runs (hB : 1 < B) (S : ℕ) : ∀ (l acc : List LState) (k : ℕ), acc.length ≤ k →
    (∀ s ∈ l, sz s.1 ≤ S) →
    Runs Δ' B fDedupAux [toVal acc, toVal l]
      (toVal (l.foldl (fun acc s => if acc.any (fun t => decide (t.1 = s.1)) then acc else acc ++ [s]) acc))
      (l.length * ((30 * S + 40) * (k + l.length) + 40) + 8) := by
  intro l
  induction l with
  | nil =>
    intro acc k _ _
    refine Runs.mk (hΔ _ _ Δ_dedupAux) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp
  | cons s l ih =>
    intro acc k hk hS
    have hsS := hS s (List.mem_cons_self ..)
    have h1 := hasKey_runs hΔ B hB s acc
    have h1' : (30 * sz s.1 + 30) * acc.length ≤ (30 * S + 30) * k := Nat.mul_le_mul (by omega) hk
    refine Runs.mk (hΔ _ _ Δ_dedupAux) ?_
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun t => decide (t.1 = s.1)) = true
    · simp only [hany] at h1
      have h2 := ih acc (k + 1) (by omega) (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      simp only [hany, if_true]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs21487_6 ?hrun21487_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.iteT);
         (on_goal 2 => apply Runs.evle ?hargs21487_9 ?hrun21487_9);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => simp);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le l.length, Nat.zero_le k, Nat.zero_le S, Nat.zero_le (S * k),
          Nat.zero_le (S * l.length), Nat.zero_le (l.length * k), Nat.zero_le (l.length * l.length),
          Nat.zero_le (S * l.length * l.length), Nat.zero_le (S * l.length * k)]
    · have hany' : acc.any (fun t => decide (t.1 = s.1)) = false := Bool.eq_false_iff.2 hany
      simp only [hany'] at h1
      have h2 := ih (acc ++ [s]) (k + 1) (by simp; omega) (fun x hx => hS x (List.mem_cons_of_mem _ hx))
      have h3 := append_runs (ext1' hΔ) B acc [s]
      simp only [hany', Bool.false_eq_true, if_false]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs22164_6 ?hrun22164_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.iteF);
         (on_goal 2 => apply Runs.evle ?hargs22164_9 ?hrun22164_9);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => assumption); (on_goal 2 => rfl);
         (on_goal 2 => apply Runs.evle ?hargs22164_20 ?hrun22164_20);
         (on_goal 6 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.cons);
         (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
         (on_goal 7 => apply EvLe.lit); (on_goal 11 => exact EvLL.nil); (on_goal 4 => rfl);
         (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
         (on_goal 4 => assumption); (on_goal 2 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le l.length, Nat.zero_le k, Nat.zero_le S, Nat.zero_le (S * k),
          Nat.zero_le (S * l.length), Nat.zero_le (l.length * k), Nat.zero_le (l.length * l.length),
          Nat.zero_le (S * l.length * l.length), Nat.zero_le (S * l.length * k)]

theorem dedupKey_runs (hB : 1 < B) (S : ℕ) (l : List LState) (hS : ∀ s ∈ l, sz s.1 ≤ S) :
    Runs Δ' B fDedupKey [toVal l] (toVal (dedupKey l))
      (l.length * ((30 * S + 40) * l.length + 40) + 16) := by
  have h := dedupAux_runs hΔ B hB S l [] 0 (by simp) hS
  simp only [zero_add] at h
  refine Runs.mk (hΔ _ _ Δ_dedupKey) ?_
  show EvLe Δ' B _ dedupKeyTm (toVal (l.foldl _ [])) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs22899_0 ?hrun22899_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem mkState_runs (hB : 1 < B) (z i j : ℕ) (s : LState) :
    Runs Δ' B fMkState [toVal (z, (i, j)), toVal s] (toVal (push s.1 z, (i, j) :: s.2))
      (80 * (s.1.length + 1) ^ 2 + 40) := by
  have h := E1A.push_runs (Ext.trans extA hΔ) B hB z s.1
  refine Runs.mk (hΔ _ _ Δ_mkState) ?_
  obtain ⟨u, v⟩ := s
  apply EvLe.mono
  · (apply EvLe.cons; apply Runs.evle ?hargs23255_1 ?hrun23255_1; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.fst); (on_goal 2 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption); apply EvLe.cons;
     apply EvLe.cons; apply EvLe.fst; apply EvLe.snd; apply EvLe.var;
     (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
     (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.var); rfl; rfl; rfl)
  · simp only []; omega

omit hΔ in
theorem length_push_le (t : List ℕ) (y : ℕ) : (push t y).length ≤ t.length + 1 := by
  simp only [push, List.length_append, List.length_singleton]
  have := length_cut_le t y; omega

theorem cellOf_runs (hB : 200 < B) (M Lt : ℕ) (i j z : ℕ) (up left diag : List LState)
    (hM : up.length + left.length + diag.length ≤ M)
    (hLt : ∀ s ∈ up ++ left ++ diag, s.1.length ≤ Lt) :
    Runs Δ' B fCellOf [toVal i, toVal j, toVal z, toVal up, toVal left, toVal diag]
      (toVal (cellOf i j z up left diag)) (500 * (M + 1) ^ 2 * (Lt + 2) ^ 2) := by
  have hB1 : 1 < B := by omega
  have hmk : ∀ s ∈ up ++ left ++ diag, Runs Δ' B fMkState [toVal (z, (i, j)), toVal s]
      (toVal (push s.1 z, (i, j) :: s.2)) (80 * (Lt + 1) ^ 2 + 40) := by
    intro s hs
    refine (mkState_runs hΔ B hB1 z i j s).mono ?_
    have := hLt s hs
    have : (s.1.length + 1) ^ 2 ≤ (Lt + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hmap := Lib1.map_runs (ext1' hΔ) B fMkState (toVal (z, (i, j)))
    (fun s : LState => ((push s.1 z, (i, j) :: s.2) : LState)) (fun _ => 80 * (Lt + 1) ^ 2 + 40)
    (up ++ left ++ diag) hmk
  have hsum : ((up ++ left ++ diag).map (fun _ => 80 * (Lt + 1) ^ 2 + 40)).sum =
      (up ++ left ++ diag).length * (80 * (Lt + 1) ^ 2 + 40) := by
    generalize up ++ left ++ diag = m
    induction m with
    | nil => simp
    | cons x m ih => simp [ih]; ring
  rw [hsum] at hmap
  have hlen : (up ++ left ++ diag).length = up.length + left.length + diag.length := by simp; omega
  have hS : ∀ s ∈ (up ++ left ++ diag).map (fun s : LState => ((push s.1 z, (i, j) :: s.2) : LState)),
      sz s.1 ≤ 2 * Lt + 3 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have h1 := length_push_le t.1 z
    have h2 := hLt t ht
    show sz (push t.1 z) ≤ _
    rw [sz_list_nat]; omega
  have hdk := dedupKey_runs hΔ B hB1 (2 * Lt + 3) _ hS
  rw [List.length_map, hlen] at hdk
  have h4 := append_runs (ext1' hΔ) B up left
  have h5 := append_runs (ext1' hΔ) B (up ++ left) diag
  simp only [List.length_append] at h5
  rw [hlen] at hmap
  have hfm : fMkState < B := by show 145 < B; omega
  refine Runs.mk (hΔ _ _ Δ_cellOf) ?_
  show EvLe Δ' B _ cellOfTm (toVal (dedupKey ((up ++ left ++ diag).map _))) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs25590_0 ?hrun25590_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs25590_2 ?hrun25590_2); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.lit); (on_goal 6 => apply EvLL.cons);
     (on_goal 6 => apply EvLe.cons); (on_goal 6 => apply EvLe.var);
     (on_goal 7 => apply EvLe.cons); (on_goal 7 => apply EvLe.var); (on_goal 8 => apply EvLe.var);
     (on_goal 12 => apply EvLL.cons);
     (on_goal 12 => apply Runs.evle ?hargs25590_12 ?hrun25590_12);
     (on_goal 16 => apply EvLL.cons);
     (on_goal 14 => apply Runs.evle ?hargs25590_14 ?hrun25590_14);
     (on_goal 18 => apply EvLL.cons); (on_goal 16 => apply EvLe.var);
     (on_goal 17 => apply EvLL.cons); (on_goal 17 => apply EvLe.var);
     (on_goal 18 => exact EvLL.nil); (on_goal 16 => rfl); (on_goal 16 => rfl);
     (on_goal 16 => assumption); (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
     (on_goal 15 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => assumption);
     (on_goal 12 => exact EvLL.nil); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · have hu : up.length ≤ up.length + left.length + diag.length := by omega
    have hul : up.length + left.length ≤ up.length + left.length + diag.length := by omega
    generalize up.length + left.length + diag.length = n at *
    have f2 : n * n ≤ M * M := Nat.mul_le_mul hM hM
    have f3 : n * Lt ≤ M * Lt := Nat.mul_le_mul_right Lt hM
    have f4 : n * n * Lt ≤ M * M * Lt := Nat.mul_le_mul_right Lt f2
    have f5 : n * Lt * Lt ≤ M * Lt * Lt := Nat.mul_le_mul_right Lt f3
    nlinarith [Nat.zero_le M, Nat.zero_le Lt, Nat.zero_le (M * Lt), Nat.zero_le (M * M),
      Nat.zero_le (M * M * Lt), Nat.zero_le (M * Lt * Lt), Nat.zero_le (M * M * Lt * Lt),
      Nat.zero_le (Lt * Lt), Nat.zero_le n, Nat.zero_le (n * Lt)]

theorem rowCells_runs_abs (hB : 200 < B) (N Lt i x : ℕ) :
    ∀ (bl : List ℕ) (j : ℕ) (ups : List (List LState)) (diag left : List LState),
    (∀ y ∈ bl, x + y < B) → j + bl.length + 2 < B →
    (∀ m < bl.length, Good N Lt (ups.getD m [])) → Good N Lt diag → Good N Lt left →
    (∀ m < bl.length, Good N Lt ((rowCells i x bl j ups diag left).getD m [])) →
    Runs Δ' B fRowCells [toVal i, toVal x, toVal bl, toVal j, toVal ups, toVal diag, toVal left]
      (toVal (rowCells i x bl j ups diag left))
      (bl.length * (500 * (3 * N + 1) ^ 2 * (Lt + 2) ^ 2 + 100) + 8) := by
  intro bl
  induction bl with
  | nil =>
    intro j ups diag left _ _ _ _ _ _
    refine Runs.mk (hΔ _ _ Δ_rowCells) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp [rowCells]
  | cons y b ih =>
    intro j ups diag left hxy hj hups hdiag hleft hout
    have hB1 : 1 < B := by omega
    have hc0 : Good N Lt (ups.headD []) := by rw [headD_eq]; exact hups 0 (by simp)
    have hcell := cellOf_runs hΔ B hB (3 * N) Lt i j (x + y) (ups.headD []) left diag
      (by have := hc0.1; have := hleft.1; have := hdiag.1; omega)
      (by
        intro s hs
        simp only [List.mem_append] at hs
        rcases hs with (hs | hs) | hs
        · exact hc0.2 s hs
        · exact hleft.2 s hs
        · exact hdiag.2 s hs)
    have hgc : Good N Lt (cellOf i j (x + y) (ups.headD []) left diag) := by
      have := hout 0 (by simp)
      simpa [rowCells] using this
    have hrec := ih (j + 1) ups.tail (ups.headD []) (cellOf i j (x + y) (ups.headD []) left diag)
      (fun y' hy' => hxy y' (List.mem_cons_of_mem _ hy'))
      (by simp only [List.length_cons] at hj; omega)
      (by
        intro m hm
        rw [tail_getD]
        exact hups (m + 1) (by simp only [List.length_cons]; omega))
      hc0 hgc
      (by
        intro m hm
        have := hout (m + 1) (by simp only [List.length_cons]; omega)
        simpa [rowCells] using this)
    have hxy0 := hxy y (List.mem_cons_self ..)
    have hj1 : j + 1 < B := by simp only [List.length_cons] at hj; omega
    clear ih hout hups hdiag hleft hxy hc0 hgc
    refine Runs.mk (hΔ _ _ Δ_rowCells) ?_
    simp only [rowCells]
    rcases ups with _ | ⟨u, us⟩
    · simp only [List.headD_nil, List.tail_nil] at hcell hrec
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs28639_7 ?hrun28639_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.add); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.iteT);
         (on_goal 12 => apply EvLe.isNatT); (on_goal 12 => apply EvLe.var);
         (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => simp);
         (on_goal 12 => apply EvLe.lit); (on_goal 14 => apply EvLL.cons);
         (on_goal 14 => apply EvLe.var); (on_goal 15 => apply EvLL.cons);
         (on_goal 15 => apply EvLe.var); (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.var;
         (on_goal 2 => apply Runs.evle ?hargs28639_43 ?hrun28639_43);
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.add); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => apply EvLe.lit); (on_goal 14 => apply EvLL.cons);
         (on_goal 14 => apply EvLe.iteT); (on_goal 14 => apply EvLe.isNatT);
         (on_goal 14 => apply EvLe.var); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => simp); (on_goal 14 => apply EvLe.lit);
         (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.iteT);
         (on_goal 16 => apply EvLe.isNatT); (on_goal 16 => apply EvLe.var);
         (on_goal 16 => rfl); (on_goal 16 => rfl); (on_goal 16 => simp);
         (on_goal 16 => apply EvLe.lit); (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply EvLe.var); (on_goal 19 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => omega);
         (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le b.length]
    · simp only [List.headD_cons, List.tail_cons] at hcell hrec
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs28814_7 ?hrun28814_7; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply EvLe.add); (on_goal 5 => apply EvLe.var);
         (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons); (on_goal 12 => apply EvLe.iteF);
         (on_goal 12 => apply EvLe.isNatF); (on_goal 12 => apply EvLe.var);
         (on_goal 12 => rfl); (on_goal 12 => rfl); (on_goal 12 => rfl);
         (on_goal 12 => apply EvLe.fst); (on_goal 12 => apply EvLe.var);
         (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.var);
         (on_goal 16 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => assumption); apply EvLe.cons; apply EvLe.var;
         (on_goal 2 => apply Runs.evle ?hargs28814_43 ?hrun28814_43);
         (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.snd);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
         (on_goal 7 => apply EvLe.add); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => apply EvLe.lit); (on_goal 14 => apply EvLL.cons);
         (on_goal 14 => apply EvLe.iteF); (on_goal 14 => apply EvLe.isNatF);
         (on_goal 14 => apply EvLe.var); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => rfl); (on_goal 14 => apply EvLe.snd); (on_goal 14 => apply EvLe.var);
         (on_goal 16 => apply EvLL.cons); (on_goal 16 => apply EvLe.iteF);
         (on_goal 16 => apply EvLe.isNatF); (on_goal 16 => apply EvLe.var);
         (on_goal 16 => rfl); (on_goal 16 => rfl); (on_goal 16 => rfl);
         (on_goal 16 => apply EvLe.fst); (on_goal 16 => apply EvLe.var);
         (on_goal 18 => apply EvLL.cons); (on_goal 18 => apply EvLe.var);
         (on_goal 19 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => omega); (on_goal 3 => rfl);
         (on_goal 3 => omega); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl)
      · simp only [List.length_cons]
        nlinarith [Nat.zero_le b.length]

theorem rowCells_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (i : ℕ) (bl : List ℕ) (j : ℕ) (ups : List (List LState)) (diag left : List LState) (hbl : bl = b.drop j)
    (hup : ∀ m, m < bl.length → UpOk a b i (j + m) (ups.getD m []))
    (hdiag : DiagOk a b i j diag) (hleft : LeftOk a b i j left)
    (hxB : L₁ + L₂ < B) (hjB : j + bl.length + 2 < B) :
    Runs Δ' B fRowCells [toVal i, toVal (a.getD i 0), toVal bl, toVal j, toVal ups, toVal diag, toVal left]
      (toVal (rowCells i (a.getD i 0) bl j ups diag left))
      (bl.length * (500 * (3 * NB L₁ L₂ + 1) ^ 2 * (LB L₁ L₂ + 2) ^ 2 + 100) + 8) := by
  have hok := rowCells_ok a b i bl j ups diag left hbl hup hdiag hleft
  refine rowCells_runs_abs hΔ B hB (NB L₁ L₂) (LB L₁ L₂) i (a.getD i 0) bl j ups diag left ?_ hjB
    (fun m hm => good_of_upOk ha hb (hup m hm)) (good_of_diagOk ha hb hdiag) (good_of_leftOk ha hb hleft)
    (fun m hm => good_of_cell ha hb (hok.2 m hm))
  intro y hy
  have hy' : y ∈ b := by rw [hbl] at hy; exact List.mem_of_mem_drop hy
  have := getD_le_of_all ha i
  have := hb y hy'
  omega

/-- cost of one cell / one row of the DP -/
abbrev cellB (L₁ L₂ : ℕ) : ℕ := 500 * (3 * NB L₁ L₂ + 1) ^ 2 * (LB L₁ L₂ + 2) ^ 2

abbrev rowB (L₁ L₂ nb : ℕ) : ℕ := nb * (cellB L₁ L₂ + 100) + 8

theorem latRows_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (hBB : L₁ + L₂ + a.length + b.length + 8 < B) :
    ∀ (al : List ℕ) (i : ℕ) (prev : List (List LState)), al = a.drop i →
    (al ≠ [] → ∀ m, m < b.length → UpOk a b i m (prev.getD m [])) →
    Runs Δ' B fLatRows [toVal b, toVal i, toVal al, toVal prev] (toVal (latticeRows b i al prev))
      (al.length * (rowB L₁ L₂ b.length + 100) + 8) := by
  intro al
  induction al with
  | nil =>
    intro i prev _ _
    refine Runs.mk (hΔ _ _ Δ_latRows) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.var; rfl)
    · simp [latticeRows]
  | cons x al' ih =>
    intro i prev hal hup'
    have hup := hup' (by simp)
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
    have hrun := rowCells_runs hΔ B hB a b L₁ L₂ ha hb i b 0 prev (if i = 0 then [([], [])] else []) []
      rfl (by simpa using hup)
      ⟨fun h => by simp [h.1], fun h1 h2 => by
          rcases h1 with h1 | h1
          · exact absurd ⟨h1, rfl⟩ h2
          · have hne : i ≠ 0 := fun h => h2 ⟨h, rfl⟩
            simp [hne], fun i' j' _ h => by omega⟩
      ⟨fun _ => rfl, fun j' h => by omega⟩ (by omega) (by omega)
    rw [hx] at hrun hrow
    have hih := ih (i + 1)
      (rowCells i x b 0 prev (if i = 0 then [([], [])] else []) []) hal' (by
        intro _ m hm
        refine ⟨fun h => by omega, fun i' hi' => ?_⟩
        have : i' = i := by omega
        subst this
        simpa using hrow.2 m hm)
    have hi1 : i + 1 < B := by omega
    have hxB : x ≤ L₁ := by rw [← hx]; exact getD_le_of_all ha i
    refine Runs.mk (hΔ _ _ Δ_latRows) ?_
    simp only [latticeRows]
    clear ih hup' hup hrow
    by_cases hi0 : i = 0
    · subst hi0
      simp only [if_true] at hrun hih ⊢
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs33014_6 ?hrun33014_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.add); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLe.lit); (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons);
         (on_goal 12 => apply Runs.evle ?hargs33014_17 ?hrun33014_17);
         (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
         (on_goal 15 => apply EvLe.var); (on_goal 17 => apply EvLL.cons);
         (on_goal 17 => apply EvLe.var); (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply EvLe.lit); (on_goal 20 => apply EvLL.cons);
         (on_goal 20 => apply EvLe.var); (on_goal 21 => apply EvLL.cons);
         (on_goal 21 => apply EvLe.iteT); (on_goal 21 => apply EvLe.eq);
         (on_goal 21 => apply EvLe.var); (on_goal 22 => apply EvLe.lit); (on_goal 21 => rfl);
         (on_goal 21 => omega); (on_goal 21 => rfl); (on_goal 21 => rfl);
         (on_goal 21 => simp); (on_goal 21 => apply EvLe.cons);
         (on_goal 21 => apply EvLe.cons); (on_goal 21 => apply EvLe.lit);
         (on_goal 23 => apply EvLe.lit); (on_goal 27 => apply EvLe.lit);
         (on_goal 30 => apply EvLL.cons); (on_goal 30 => apply EvLe.lit);
         (on_goal 32 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => omega);
         (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl);
         (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => assumption);
         (on_goal 12 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
         (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons]; nlinarith
    · simp only [hi0, if_false] at hrun hih ⊢
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs33143_6 ?hrun33143_6; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.var); (on_goal 3 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.add); (on_goal 3 => apply EvLe.var);
         (on_goal 4 => apply EvLe.lit); (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply EvLe.snd); (on_goal 10 => apply EvLe.var);
         (on_goal 12 => apply EvLL.cons);
         (on_goal 12 => apply Runs.evle ?hargs33143_17 ?hrun33143_17);
         (on_goal 16 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
         (on_goal 15 => apply EvLL.cons); (on_goal 15 => apply EvLe.fst);
         (on_goal 15 => apply EvLe.var); (on_goal 17 => apply EvLL.cons);
         (on_goal 17 => apply EvLe.var); (on_goal 18 => apply EvLL.cons);
         (on_goal 18 => apply EvLe.lit); (on_goal 20 => apply EvLL.cons);
         (on_goal 20 => apply EvLe.var); (on_goal 21 => apply EvLL.cons);
         (on_goal 21 => apply EvLe.iteF); (on_goal 21 => apply EvLe.eq);
         (on_goal 21 => apply EvLe.var); (on_goal 22 => apply EvLe.lit); (on_goal 21 => rfl);
         (on_goal 21 => omega); (on_goal 21 => rfl); (on_goal 21 => rfl);
         (on_goal 21 => simp [ * ]); (on_goal 21 => apply EvLe.lit);
         (on_goal 23 => apply EvLL.cons); (on_goal 23 => apply EvLe.lit);
         (on_goal 25 => exact EvLL.nil); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => rfl); (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => rfl);
         (on_goal 14 => omega); (on_goal 14 => rfl); (on_goal 14 => omega);
         (on_goal 14 => rfl); (on_goal 14 => assumption); (on_goal 12 => exact EvLL.nil);
         (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp only [List.length_cons]; nlinarith

theorem lastD_runs (hB : 1 < B) (l : List (List LState)) :
    Runs Δ' B fLastD [toVal l] (toVal (l.getLast?.getD [])) (12 * l.length + 8) := by
  induction l with
  | nil =>
    refine Runs.mk (hΔ _ _ Δ_lastD) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  | cons x l ih =>
    refine Runs.mk (hΔ _ _ Δ_lastD) ?_
    cases l with
    | nil =>
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.snd; apply EvLe.var; rfl; rfl; simp; apply EvLe.fst;
         apply EvLe.var; rfl)
      · simp
    | cons y l =>
      have hg : (x :: y :: l).getLast?.getD [] = (y :: l).getLast?.getD [] := by
        simp [List.getLast?_cons_cons]
      rw [hg]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.snd; apply EvLe.var; rfl; rfl; rfl;
         apply Runs.evle ?hargs33767_13 ?hrun33767_13; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.snd); (on_goal 2 => apply EvLe.var);
         (on_goal 4 => exact EvLL.nil); (on_goal 2 => rfl); (on_goal 2 => assumption))
      · simp only [List.length_cons] at *; omega

theorem latticeStates_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁)
    (hb : ∀ x ∈ b, x ≤ L₂) (hBB : L₁ + L₂ + a.length + b.length + 8 < B) :
    Runs Δ' B fLatticeStates [toVal a, toVal b] (toVal (latticeStates a b))
      (a.length * (rowB L₁ L₂ b.length + 100) + 8 + 12 * b.length + 8 + 30) := by
  have hB1 : 1 < B := by omega
  by_cases ha' : a = []
  · subst ha'
    refine Runs.mk (hΔ _ _ Δ_latticeStates) ?_
    apply EvLe.mono
    · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  by_cases hb' : b = []
  · subst hb'
    obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha'
    refine Runs.mk (hΔ _ _ Δ_latticeStates) ?_
    apply EvLe.mono
    · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
       apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
    · simp
  obtain ⟨x, a', rfl⟩ := List.exists_cons_of_ne_nil ha'
  obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb'
  have hrows := latticeRows_ok (x :: a') (y :: b') (x :: a') 0 [] (by simp) (by simp)
    (by intro m hm; exact ⟨fun _ => by simp, fun i' h => by omega⟩)
  have h1 := latRows_runs hΔ B hB (x :: a') (y :: b') L₁ L₂ ha hb hBB (x :: a') 0 [] (by simp)
    (fun _ m hm => ⟨fun _ => by simp, fun i' h => by omega⟩)
  have h2 := lastD_runs hΔ B hB1 (latticeRows (y :: b') 0 (x :: a') [])
  rw [hrows.1] at h2
  have hls : latticeStates (x :: a') (y :: b') = (latticeRows (y :: b') 0 (x :: a') []).getLast?.getD [] := rfl
  rw [hls]
  refine Runs.mk (hΔ _ _ Δ_latticeStates) ?_
  apply EvLe.mono
  · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
     apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl;
     apply Runs.evle ?hargs35253_12 ?hrun35253_12; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply Runs.evle ?hargs35253_14 ?hrun35253_14); (on_goal 6 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.lit);
     (on_goal 7 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
     (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.lit);
     (on_goal 10 => exact EvLL.nil); (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl);
     (on_goal 4 => rfl); (on_goal 4 => omega); (on_goal 4 => rfl); (on_goal 4 => assumption);
     (on_goal 2 => exact EvLL.nil); (on_goal 2 => assumption))
  · omega

theorem fstF_runs (ctx : Val) (s : LState) : Runs Δ' B fFstF [ctx, toVal s] (toVal s.1) 3 := by
  refine Runs.mk (hΔ _ _ Δ_fstF) ?_
  apply EvLe.mono
  · (apply EvLe.fst; apply EvLe.var; rfl)
  · omega

/-- **`ringTypList`**: cost `6000 (|a|+1)(|b|+1) (4^(L₁+L₂+1)+1)^2 (2(L₁+L₂)+3)^2` for entries `≤ L₁`, `≤ L₂`. -/
theorem ringTypList_runs (hB : 200 < B) (a b : List ℕ) (L₁ L₂ : ℕ) (ha : ∀ x ∈ a, x ≤ L₁)
    (hb : ∀ x ∈ b, x ≤ L₂) (hBB : L₁ + L₂ + a.length + b.length + 8 < B) :
    Runs Δ' B fRingTypList [toVal a, toVal b] (toVal (ringTypList a b))
      (6000 * (a.length + 1) * (b.length + 1) * (4 ^ (L₁ + L₂ + 1) + 1) ^ 2 * (2 * (L₁ + L₂) + 1 + 2) ^ 2) := by
  have h1 := latticeStates_runs hΔ B hB a b L₁ L₂ ha hb hBB
  have hlen := latticeStates_length_le ha hb
  have h2 := Lib1.map_runs (ext1' hΔ) B fFstF (Val.nat 0) Prod.fst (fun _ => 3) (latticeStates a b)
    (fun s _ => fstF_runs hΔ B (Val.nat 0) s)
  have hs : ((latticeStates a b).map (fun _ => 3)).sum = 3 * (latticeStates a b).length := by
    generalize latticeStates a b = m
    induction m with
    | nil => simp
    | cons x m ih => simp; omega
  rw [hs] at h2
  have hfF : fFstF < B := by show 151 < B; omega
  have hA := ringArith a.length b.length (4 ^ (L₁ + L₂ + 1)) (2 * (L₁ + L₂) + 1)
  refine Runs.mk (hΔ _ _ Δ_ringTypList) ?_
  show EvLe Δ' B _ ringTypListTm (toVal ((latticeStates a b).map Prod.fst)) _
  apply EvLe.mono
  · (apply Runs.evle ?hargs36714_0 ?hrun36714_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.lit);
     (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply Runs.evle ?hargs36714_6 ?hrun36714_6);
     (on_goal 10 => apply EvLL.cons); (on_goal 8 => apply EvLe.var);
     (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.var);
     (on_goal 10 => exact EvLL.nil); (on_goal 8 => rfl); (on_goal 8 => rfl);
     (on_goal 8 => assumption); (on_goal 6 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · simp only [rowB, cellB, NB, LB] at *
    omega

end proofs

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

theorem extC : E1C.Δ ⊑ e1Δ := Ext.trans E1D.extC ext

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

/-! ## `NT` -/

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

/-! ## `allChains` -/

/-! ## `introPlans` -/

end CT

end Lax689794Proofs.Chars

end SourceModule61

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

/-! ## `RT` -/

/-! ## `NT` -/

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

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

theorem Δ_subC (rid : ℕ) : e2Δ rid fSubC = some subCTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fSubC by decide)]; rfl

theorem Δ_subMap (rid : ℕ) : e2Δ rid fSubMap = some subMapTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fSubMap by decide)]; rfl

theorem Δ_leK (rid : ℕ) : e2Δ rid fLeK = some leKTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fLeK by decide)]; rfl

theorem Δ_allLe (rid : ℕ) : e2Δ rid fAllLe = some allLeTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fAllLe by decide)]; rfl

theorem Δ_joinYs (rid : ℕ) : e2Δ rid fJoinYs = some (joinYsTm rid) := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fJoinYs by decide)]; rfl

theorem Δ_mkNode (rid : ℕ) : e2Δ rid fMkNode = some mkNodeTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fMkNode by decide)]; rfl

theorem Δ_mapKK (rid : ℕ) : e2Δ rid fMapKK = some mapKKTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fMapKK by decide)]; rfl

theorem Δ_joinC (rid : ℕ) : e2Δ rid fJoinC = some joinCTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fJoinC by decide)]; rfl

theorem Δ_joinKids (rid : ℕ) : e2Δ rid fJoinKids = some joinKidsTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fJoinKids by decide)]; rfl

theorem Δ_consTo (rid : ℕ) : e2Δ rid fConsTo = some consToTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fConsTo by decide)]; rfl

theorem Δ_consAll (rid : ℕ) : e2Δ rid fConsAll = some consAllTm := by
  simp [e2Δ, layerΔ_ge (e2Tbl rid) (show 128 ≤ fConsAll by decide)]; rfl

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

theorem sum_wt : ∀ ks : List CT, (ks.map wt).sum + ks.length = 2 * countL ks
  | [] => by simp [countL]
  | k :: ks => by
    have h := sum_wt ks
    have h1 := count_ge_one k
    simp only [List.map_cons, List.sum_cons, List.length_cons, countL, wt]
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

theorem ext2 (hΔ : e2Δ rid ⊑ Δ') : Lib2.Δ ⊑ Δ' := Ext.trans Lib.ext2 (Ext.trans (ext_lib rid) hΔ)

theorem ext4 (hΔ : e2Δ rid ⊑ Δ') : Lib4.Δ ⊑ Δ' := Ext.trans Lib.ext4 (Ext.trans (ext_lib rid) hΔ)

end ext

/-! ## `verts` -/

/-! ## `keyLe`, `sortKids` -/

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Sz` -/

/-!
# sizes never grow under `norm`, `relabel (erase ·)`, `filter`, `sort`, `typical`

`sz_norm_le : sz (norm c) ≤ sz c` and the same for `forgetC`.  These make the cost of `norm` and `forgetC` bounds in terms of
the *input* size only.
-/

/-! ### `Lax689794Proofs.Fun.E2Norm` -/

/-!
# `keep`, `normNode`, `norm` as F-functions

* `keep_runs`, `normNode_runs` (cost `3000 (m+1) (s+1)^4`, `m` = number of kids);
* `norm_runs_aux` : `Runs fNorm [toVal c] (toVal (norm c)) (3100 · wt c · (sz c + 1)^4)`, `wt c = 2 count c - 1`
  (the per-node local cost is charged through the potential `tree_step` of `E2Base`);
* `norm_runs` : cost `6200 (s + 1)^5` for `sz c ≤ s`, hypothesis `14000 (s+1)^5 < B`.
-/

/-! ### `Lax689794Proofs.Fun.E2Forget` -/

/-!
# `forgetC` as an F-function

`relE x c = relabel (·.erase x) c` (id 168, also the `map` callee of its own recursion) and `forgetC x c = norm (relE x c)`.
Cost `≤ 7000 (s + 1)^5` for `sz c ≤ s`.
-/

/-! ### `Lax689794Proofs.Fun.E2Join1` -/

section

/-!
# `joinC`, part 1 — Lean-level facts and the helpers (`subMap`, `allLe`, `joinYs`, `mapKK`, `consAll`)

Notation: `xb nb k = cbound nb k 1 = 2^(4(nb+k+2))` (so `cbound nb k m = (xb nb k)^m`);  `4^(2k+1) ≤ xb`, `k+1 ≤ xb`, `256 ≤ xb`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

/-! ## Lean-level facts -/

/-- `ys` of `joinC`. -/
def joinYsL (c kmax : ℕ) (y y' : List ℕ) : List (List ℕ) :=
  (((ringTypList y y').map (fun d => d.map (· - c))).dedup).filter (fun d => d.all (· ≤ kmax))

theorem cbound_eq_pow (b k m : ℕ) : cbound b k m = (cbound b k 1) ^ m := by
  unfold cbound; rw [← pow_mul]; congr 1; ring

abbrev xb (nb k : ℕ) : ℕ := cbound nb k 1

theorem xb_ge (nb k : ℕ) : 256 ≤ xb nb k := by
  unfold xb cbound
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem xb_ring (nb k : ℕ) : 4 ^ (2 * k + 1) ≤ xb nb k := by
  unfold xb cbound
  calc 4 ^ (2 * k + 1) = 2 ^ (2 * (2 * k + 1)) := by rw [pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem xb_k (nb k : ℕ) : k + 1 ≤ xb nb k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  unfold xb cbound
  have : 2 ^ k ≤ 2 ^ ((2 * nb + 2 * k + 4) * (2 * 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem ringTypList_mem_length_le {a b d : List ℕ} {L₁ L₂ : ℕ} (ha : ∀ x ∈ a, x ≤ L₁) (hb : ∀ x ∈ b, x ≤ L₂)
    (hd : d ∈ ringTypList a b) : d.length ≤ 2 * (L₁ + L₂) + 1 := by
  unfold ringTypList at hd
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hd
  obtain ⟨-, hty⟩ := latticeStates_sound hs
  rw [hty]
  exact typical_length_le' (pathSum_le ha hb _)

theorem countL_eq_sum : ∀ ks : List CT, countL ks = (ks.map count).sum
  | [] => by simp [countL]
  | k :: ks => by simp [countL, countL_eq_sum ks]

theorem sum_pow_le {Z : ℕ} (hZ : 2 ≤ Z) : ∀ l : List ℕ, (∀ c ∈ l, 1 ≤ c) → (l.map (fun c => Z ^ c)).sum ≤ Z ^ l.sum
  | [], _ => by simp
  | c :: l, h => by
    have hc := h c (by simp)
    have ih := sum_pow_le hZ l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, pow_add]
    by_cases hl : l = []
    · subst hl; simp
    · have hs : 1 ≤ l.sum := by
        obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl
        have := h x (by simp); simp only [List.sum_cons]; omega
      have h1 : 2 ≤ Z ^ c := le_trans hZ (by calc Z = Z ^ 1 := (pow_one Z).symm
                                                  _ ≤ Z ^ c := Nat.pow_le_pow_right (by omega) hc)
      have h2 : 2 ≤ Z ^ l.sum := le_trans hZ (by calc Z = Z ^ 1 := (pow_one Z).symm
                                                    _ ≤ Z ^ l.sum := Nat.pow_le_pow_right (by omega) hs)
      nlinarith

theorem sum_count_pow_le {Z : ℕ} (hZ : 2 ≤ Z) (ks : List CT) :
    (ks.map (fun k => Z ^ count k)).sum ≤ Z ^ countL ks := by
  have := sum_pow_le hZ (ks.map count) (by intro c hc; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc; exact count_ge_one k)
  rw [countL_eq_sum]
  simpa [List.map_map, Function.comp_def] using this

theorem sum_count_mul (ks : List CT) (R : ℕ) : (ks.map (fun k => count k * R)).sum = countL ks * R := by
  induction ks with
  | nil => simp [countL]
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, countL, ih]; ring

theorem sum_map_const_mul {α : Type} (l : List α) (c : ℕ) : (l.map (fun _ => c)).sum = l.length * c := by
  simp [List.map_const', List.sum_replicate]

theorem sum_map_le_card {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_card_nsmul (l.map f) c (by
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha)
  simpa using this

/-! ## `Runs` helpers -/

section helpers

variable {rid : ℕ} {Δ' : ℕ → Option Tm} (hΔ : e2Δ rid ⊑ Δ') (B : ℕ)

include hΔ

theorem flatMap_runs_le {α β : Type} [ToVal α] [ToVal β] (fid : ℕ) (ctx : Val) (g : α → List β) (cf : α → ℕ)
    (l : List α) (n c : ℕ) (hn : ∀ a ∈ l, (g a).length ≤ n) (hc : ∀ a ∈ l, cf a ≤ c)
    (hf : ∀ a ∈ l, Runs Δ' B fid [ctx, toVal a] (toVal (g a)) (cf a)) :
    Runs Δ' B fFlatMap [.nat fid, ctx, toVal l] (toVal (l.flatMap g)) (l.length * (c + 10 * n + 20) + 8) := by
  refine (Lib1.flatMap_runs (ext1 hΔ) B fid ctx g cf l hf).mono ?_
  have := sum_map_le_card l (fun a => cf a + 10 * (g a).length + 20) (c + 10 * n + 20)
    (fun a ha => by have := hc a ha; have := hn a ha; omega)
  omega

theorem subC_runs (c e : ℕ) : Runs Δ' B fSubC [toVal c, toVal e] (toVal (e - c)) 4 := by
  refine Runs.mk (hΔ _ _ (Δ_subC rid)) ?_
  apply EvLe.mono
  · (apply EvLe.sub; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl; rfl)
  · omega

theorem subMap_runs (c : ℕ) (d : List ℕ) (hB : 1000 + 30 * d.length < B) :
    Runs Δ' B fSubMap [toVal c, toVal d] (toVal (d.map (· - c))) (30 * d.length + 20) := by
  have h := Lib1.map_runs (ext1 hΔ) B fSubC (toVal c) (fun e => e - c) (fun _ => 4) d
    (fun e _ => subC_runs hΔ B c e)
  rw [sum_map_const_mul] at h
  have hl : fSubC < B := by show 170 < B; omega
  refine Runs.mk (hΔ _ _ (Δ_subMap rid)) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs47375_0 ?hrun47375_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem leK_runs (kmax e : ℕ) (hB : 1 < B) : Runs Δ' B fLeK [toVal kmax, toVal e] (toVal (decide (e ≤ kmax))) 8 := by
  refine Runs.mk (hΔ _ _ (Δ_leK rid)) ?_
  by_cases h : e ≤ kmax
  · have h' : ¬ kmax < e := by omega
    simp only [h, decide_true, toVal_true]
    apply EvLe.mono
    · (apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; simp [ * ])
    · omega
  · have h' : kmax < e := by omega
    simp only [h, decide_false, toVal_false]
    apply EvLe.mono
    · (apply EvLe.sub; apply EvLe.lit; (on_goal 3 => apply EvLe.lt); (on_goal 3 => apply EvLe.var);
       (on_goal 4 => apply EvLe.var); omega; rfl; rfl; rfl; rfl; simp [ * ])
    · omega

theorem allLe_runs (kmax : ℕ) (d : List ℕ) (hB : 1000 + 30 * d.length < B) :
    Runs Δ' B fAllLe [toVal kmax, toVal d] (toVal (d.all (· ≤ kmax))) (30 * d.length + 20 + 8 * d.length) := by
  have h := Lib1.all_runs (ext1 hΔ) B fLeK (toVal kmax) (fun e => decide (e ≤ kmax)) (fun _ => 8) d
    (fun e _ => leK_runs hΔ B kmax e (by omega)) (by omega)
  rw [sum_map_const_mul] at h
  have hl : fLeK < B := by show 172 < B; omega
  refine Runs.mk (hΔ _ _ (Δ_allLe rid)) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs48329_0 ?hrun48329_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem joinYs_runs (S : Finset ℕ) (k : ℕ) (y y' : List ℕ) (R0 X : ℕ)
    (hy : ∀ x ∈ y, x ≤ k) (hy' : ∀ x ∈ y', x ≤ k)
    (hX : 4 ^ (2 * k + 1) ≤ X) (hkX : k + 1 ≤ X) (hX8 : 8 ≤ X)
    (hring : Runs Δ' B rid [toVal y, toVal y'] (toVal (ringTypList y y')) R0)
    (hB : R0 + 8 * S.card + 4000 * X ^ 3 + 1000 < B) :
    Runs Δ' B fJoinYs [toVal S, toVal k, toVal y, toVal y'] (toVal (joinYsL S.card k y y'))
      (R0 + 8 * S.card + 4000 * X ^ 3) := by
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hrl : (ringTypList y y').length ≤ X := by
    have := ringTypList_length_le hy hy'
    have h2 : 4 ^ (k + k + 1) = 4 ^ (2 * k + 1) := by congr 1; omega
    omega
  have hd : ∀ d ∈ ringTypList y y', d.length ≤ 4 * k + 1 := fun d hd' => by
    have := ringTypList_mem_length_le hy hy' hd'; omega
  have hB1 : 1 < B := by omega
  have hcard := Lib4.card_runs (ext4 hΔ) B S (by omega)
  have hmap := Lib1.map_runs (ext1 hΔ) B fSubMap (toVal S.card) (fun d => d.map (· - S.card))
    (fun _ => 120 * k + 50) (ringTypList y y') (fun d hd' =>
      (subMap_runs hΔ B S.card d (by have := hd d hd'; omega)).mono (by have := hd d hd'; omega))
  rw [sum_map_const_mul] at hmap
  have hl2 : ((ringTypList y y').map (fun d => d.map (· - S.card))).length = (ringTypList y y').length := by simp
  have hs2 : ∀ a ∈ (ringTypList y y').map (fun d => d.map (· - S.card)), sz a ≤ 8 * k + 3 := by
    intro a ha
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 ha
    rw [sz_list_nat, List.length_map]
    have := hd d hd'; omega
  have hdd := Lib2.dedup_runs (ext2 hΔ) B hB1 (8 * k + 3) _ hs2
  have hddl : (((ringTypList y y').map (fun d => d.map (· - S.card))).dedup).length ≤ (ringTypList y y').length := by
    have := (List.dedup_sublist ((ringTypList y y').map (fun d => d.map (· - S.card)))).length_le
    omega
  have hfilt := Lib1.filter_runs (ext1 hΔ) B fAllLe (toVal k) (fun d => d.all (· ≤ k))
    (fun _ => 152 * k + 58) (((ringTypList y y').map (fun d => d.map (· - S.card))).dedup) (fun d hd' => by
      have hd2 := List.mem_dedup.1 hd'
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd2
      have := hd d0 hd0
      refine (allLe_runs hΔ B k _ (by rw [List.length_map]; omega)).mono ?_
      rw [List.length_map]; omega)
  rw [sum_map_const_mul] at hfilt
  have hlA : fAllLe < B := by show 173 < B; omega
  have hlS : fSubMap < B := by show 171 < B; omega
  unfold joinYsL
  refine Runs.mk (hΔ _ _ (Δ_joinYs rid)) ?_
  rw [hl2] at hdd
  apply EvLe.mono
  · (apply Runs.evle ?hargs50906_0 ?hrun50906_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply Runs.evle ?hargs50906_6 ?hrun50906_6);
     (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply Runs.evle ?hargs50906_8 ?hrun50906_8);
     (on_goal 11 => apply EvLL.cons); (on_goal 9 => apply EvLe.lit);
     (on_goal 11 => apply EvLL.cons);
     (on_goal 11 => apply Runs.evle ?hargs50906_12 ?hrun50906_12);
     (on_goal 15 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
     (on_goal 14 => exact EvLL.nil); (on_goal 13 => rfl); (on_goal 13 => assumption);
     (on_goal 11 => apply EvLL.cons);
     (on_goal 11 => apply Runs.evle ?hargs50906_19 ?hrun50906_19);
     (on_goal 15 => apply EvLL.cons); (on_goal 13 => apply EvLe.var);
     (on_goal 14 => apply EvLL.cons); (on_goal 14 => apply EvLe.var);
     (on_goal 15 => exact EvLL.nil); (on_goal 13 => rfl); (on_goal 13 => rfl);
     (on_goal 13 => assumption); (on_goal 11 => exact EvLL.nil); (on_goal 9 => omega);
     (on_goal 9 => rfl); (on_goal 9 => assumption); (on_goal 7 => exact EvLL.nil);
     (on_goal 7 => assumption); (on_goal 5 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => assumption))
  · set n := (ringTypList y y').length with hn
    set m := (((ringTypList y y').map (fun d => d.map (· - S.card))).dedup).length with hm
    have h1 : n * (k + 1) ≤ X * X := Nat.mul_le_mul hrl hkX
    have h2 : m * (k + 1) ≤ X * X := Nat.mul_le_mul (le_trans hddl hrl) hkX
    have h3 : (k + 1) * (n + 1) ^ 2 ≤ X * (2 * X) ^ 2 := by
      apply Nat.mul_le_mul hkX
      exact Nat.pow_le_pow_left (by omega) 2
    have h4 : m ≤ X := le_trans hddl hrl
    nlinarith

end helpers

end E2

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E2Join2` -/

section

/-!
# `joinC` and `joinKids` as F-functions

Cost of `joinC kmax a b` for `Good B0 a`, `Good B0 b`, entries `≤ kmax`, `sz ≤ s`:

    Hb X R0 s a = 8000 (s+1) (X^3)^(count a) + count a · R0,     X = cbound |B0| kmax 1 = 2^(4(|B0|+kmax+2)),

where `R0` bounds the cost of one call of `ringTypList` on entries `≤ kmax` and length `≤ 2 kmax + 1`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E2

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees CT Lib1 Lax689794Proofs.Seq

/-- the cost bound of `joinC` -/
def Hb (X R0 s : ℕ) (c : CT) : ℕ := 8000 * (s + 1) * (X ^ 3) ^ count c + count c * R0

/-- `R0` bounds the cost of `ringTypList` on the run sequences of characteristics with entries `≤ kmax`. -/
def RingOK (Δ' : ℕ → Option Tm) (B rid R0 kmax : ℕ) : Prop :=
  ∀ y y' : List ℕ, (∀ x ∈ y, x ≤ kmax) → (∀ x ∈ y', x ≤ kmax) → y.length ≤ 2 * kmax + 1 → y'.length ≤ 2 * kmax + 1 →
    Runs Δ' B rid [toVal y, toVal y'] (toVal (ringTypList y y')) R0

theorem Hb_mono {X R0 s : ℕ} (hX : 1 ≤ X) {c c' : CT} (h : count c ≤ count c') : Hb X R0 s c ≤ Hb X R0 s c' := by
  unfold Hb
  have h1 : (X ^ 3) ^ count c ≤ (X ^ 3) ^ count c' := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) h
  have := Nat.mul_le_mul_left (8000 * (s + 1)) h1
  have := Nat.mul_le_mul_right R0 h
  nlinarith

theorem jk_step_arith (Jl r j ρ Q Hk Sr m : ℕ) (hJ : Jl ≤ j) (hr : r ≤ ρ) (hQ : Q = j * ρ) (hj : j ≤ Q)
    (hρQ : ρ ≤ Q) (hQ256 : 256 ≤ Q) :
    1 + 1 + (1 + 1 + (1 + (1 + 1 + (1 + 1 + 0)) + (Sr + m * (100 * ρ + 40) + 10) + 1 +
      (1 + (1 + (1 + (1 + 1 + (1 + 1 + 0)) + Hk + 1 + 0)) + (Jl * (30 * r + 30 + 10 * r + 20) + 8) + 1) + 1) + 1) + 1 ≤
    Hk + Sr + (m + 1) * (100 * Q + 40) + 10 := by
  have h1 : Jl * (30 * r + 30 + 10 * r + 20) ≤ j * (40 * ρ + 50) := Nat.mul_le_mul hJ (by omega)
  have h2 : j * (40 * ρ + 50) ≤ 90 * Q := by nlinarith
  have h3 : m * (100 * ρ + 40) ≤ m * (100 * Q + 40) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem jc_arith (t Z X W A cL R0 Sc m1 m2 Yl J Sg mn : ℕ) (hXZ : X ≤ Z) (hZ8 : 8 ≤ Z) (hWA : W ≤ A)
    (hA1 : 1 ≤ A) (ht : 1 ≤ t) (hm1 : m1 ≤ t) (hm2 : m2 ≤ t) (hSc : Sc ≤ t) (hmn : mn ≤ t) (hYl : Yl ≤ X)
    (hJ : J ≤ W) (hSg : Sg ≤ 8000 * t * A + cL * R0) :
    1 + 1 + (1 + 1 + 0) + 30 * mn + 1 +
      (1 + 1 + 1 + 0 + (8 * m1 + 5) + 1 + (1 + 1 + 1 + 0 + (8 * m2 + 5) + 1) + 1 +
        (1 + 1 + (1 + (1 + 1 + 1 + (1 + 1 + 1 + 0))) + (R0 + 8 * Sc + 4000 * Z) + 1 +
          (1 + (1 + 1 + 1 + (1 + 1 + 1 + 0)) + (Sg + m1 * (100 * W + 40) + 10) + 1 +
            (1 + (1 + 1 + 1 + 1 + (1 + 0)) + (J * (30 * Yl + 30 + 10 * Yl + 20) + 8) + 1) + 1) + 1) + 1) + 1 ≤
    8000 * t * (A * Z) + (1 + cL) * R0 := by
  have h1 : m1 * (100 * W + 40) ≤ t * (100 * A + 40) := Nat.mul_le_mul hm1 (by omega)
  have h2 : J * (30 * Yl + 30 + 10 * Yl + 20) ≤ A * (40 * Z + 50) :=
    Nat.mul_le_mul (le_trans hJ hWA) (by omega)
  have hP1 : 8 * (t * A) ≤ t * A * Z := by nlinarith [Nat.zero_le (t * A)]
  have hP2 : A * Z ≤ t * A * Z := by
    have : A * Z * 1 ≤ A * Z * t := Nat.mul_le_mul_left _ ht
    nlinarith
  have hP3 : t ≤ t * A * Z := by nlinarith [Nat.zero_le t]
  have hP4 : A ≤ t * A * Z := by nlinarith [Nat.zero_le A]
  have hP5 : Z ≤ t * A * Z := by nlinarith [Nat.zero_le Z]
  have hP6 : t * A ≤ t * A * Z := by nlinarith [Nat.zero_le (t * A)]
  have hP7 : 1 ≤ t * A * Z := by nlinarith
  nlinarith

theorem sum_Hb_le {X R0 s : ℕ} (hX : 2 ≤ X ^ 3) (ks : List CT) :
    (ks.map (Hb X R0 s)).sum ≤ 8000 * (s + 1) * (X ^ 3) ^ countL ks + countL ks * R0 := by
  have e : (ks.map (Hb X R0 s)).sum =
      8000 * (s + 1) * (ks.map (fun k => (X ^ 3) ^ count k)).sum + (ks.map (fun k => count k * R0)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp only [List.map_cons, List.sum_cons, Hb] at ih ⊢; rw [ih]; ring
  have h1 := sum_count_pow_le hX ks
  have h2 := sum_count_mul ks R0
  rw [e, h2]
  nlinarith

theorem hb_ge {X R0 s : ℕ} (c : CT) (hX : 1 ≤ X) : R0 + 8 * s + 4000 * X ^ 3 ≤ Hb X R0 s c := by
  unfold Hb
  have hc := count_ge_one c
  have h3 : X ^ 3 ≤ (X ^ 3) ^ count c := by
    calc X ^ 3 = (X ^ 3) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hc
  have h4 := Nat.mul_le_mul_left (8000 * (s + 1)) h3
  have h5 : R0 ≤ count c * R0 := Nat.le_mul_of_pos_left _ (by omega)
  have h6 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h7 := Nat.mul_le_mul_left s h6
  nlinarith

theorem jkb_arith (t Z W A cL R0 m Sg : ℕ) (hZ8 : 8 ≤ Z) (hWA : W ≤ A) (hA1 : 1 ≤ A) (ht : 1 ≤ t) (hm : m ≤ t)
    (hSg : Sg ≤ 8000 * t * A + cL * R0) : Sg + m * (100 * W + 40) + 10 ≤ 8000 * t * (A * Z) + (1 + cL) * R0 := by
  have h1 : m * (100 * W + 40) ≤ t * (100 * A + 40) := Nat.mul_le_mul hm (by omega)
  have hP1 : 8 * (t * A) ≤ t * A * Z := by nlinarith [Nat.zero_le (t * A)]
  have hP3 : t ≤ t * A * Z := by nlinarith [Nat.zero_le t]
  have hP7 : 1 ≤ t * A * Z := by nlinarith
  nlinarith

section joinC

variable {rid : ℕ} {Δ' : ℕ → Option Tm} (hΔ : e2Δ rid ⊑ Δ') (B : ℕ)

include hΔ

theorem mapKK_runs (S : Finset ℕ) (ys : List (List ℕ)) (kk : List CT) (hB : 1000 + 30 * ys.length < B) :
    Runs Δ' B fMapKK [Val.cons (toVal S) (toVal ys), toVal kk] (toVal (ys.map (fun d => node S d kk)))
      (30 * ys.length + 30) := by
  have h := Lib1.map_runs (ext1 hΔ) B fMkNode (Val.cons (toVal S) (toVal kk)) (fun d => node S d kk)
    (fun _ => 8) ys (fun d _ => by
      refine Runs.mk (hΔ _ _ (Δ_mkNode rid)) ?_
      simp only [toVal_ct]
      apply EvLe.mono
      · (apply EvLe.cons; apply EvLe.fst; apply EvLe.var; (on_goal 3 => apply EvLe.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLe.snd);
         (on_goal 4 => apply EvLe.var); rfl; rfl; rfl)
      · omega)
  rw [sum_map_const_mul] at h
  have hl : fMkNode < B := by show 175 < B; omega
  refine Runs.mk (hΔ _ _ (Δ_mapKK rid)) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs57490_0 ?hrun57490_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
     (on_goal 4 => apply EvLe.cons); (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
     (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons); (on_goal 9 => apply EvLe.snd);
     (on_goal 9 => apply EvLe.var); (on_goal 11 => exact EvLL.nil); (on_goal 2 => omega);
     (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

theorem consAll_runs (rest : List (List CT)) (c : CT) (hB : 1000 + 30 * rest.length < B) :
    Runs Δ' B fConsAll [toVal rest, toVal c] (toVal (rest.map (c :: ·))) (30 * rest.length + 30) := by
  have h := Lib1.map_runs (ext1 hΔ) B fConsTo (toVal c) (fun l => c :: l) (fun _ => 6) rest (fun l _ => by
      refine Runs.mk (hΔ _ _ (Δ_consTo rid)) ?_
      apply EvLe.mono
      · (apply EvLe.cons; apply EvLe.var; (on_goal 2 => apply EvLe.var); rfl; rfl)
      · omega)
  rw [sum_map_const_mul] at h
  have hl : fConsTo < B := by show 179 < B; omega
  refine Runs.mk (hΔ _ _ (Δ_consAll rid)) ?_
  apply EvLe.mono
  · (apply Runs.evle ?hargs58053_0 ?hrun58053_0; (on_goal 4 => apply EvLL.cons);
     (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.var);
     (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.var); (on_goal 6 => exact EvLL.nil);
     (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
     (on_goal 2 => assumption))
  · omega

set_option maxHeartbeats 1000000 in
theorem joinKids_runs_aux (B0 : Finset ℕ) (kmax R0 s X : ℕ) (hXdef : X = xb B0.card kmax) (ks : List CT) :
    ∀ ks' : List CT, (∀ k ∈ ks, Good B0 k) → (∀ k' ∈ ks', Good B0 k') →
    (∀ k ∈ ks, ∀ k' ∈ ks', Runs Δ' B fJoinC [toVal kmax, toVal k, toVal k'] (toVal (joinC kmax k k'))
      (Hb X R0 s k)) →
    (ks.map (Hb X R0 s)).sum + ks.length * (100 * X ^ countL ks + 40) + 10 + 1000 < B →
    Runs Δ' B fJoinKids [toVal kmax, toVal ks, toVal ks'] (toVal (joinKids kmax ks ks'))
      ((ks.map (Hb X R0 s)).sum + ks.length * (100 * X ^ countL ks + 40) + 10) := by
  have hX256 : 256 ≤ X := hXdef ▸ xb_ge _ _
  induction ks with
  | nil =>
    intro ks' _ _ _ hB
    refine Runs.mk (hΔ _ _ (Δ_joinKids rid)) ?_
    cases ks' with
    | nil =>
      have : joinKids kmax [] [] = [[]] := rfl
      rw [this]
      simp only [toVal_cons, toVal_nil, List.map_nil, List.sum_nil, List.length_nil, countL]
      apply EvLe.mono
      · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.cons; apply EvLe.lit;
         (on_goal 3 => apply EvLe.lit); omega; rfl; omega; rfl)
      · omega
    | cons k' ks' =>
      have : joinKids kmax [] (k' :: ks') = [] := rfl
      rw [this]
      simp only [toVal_cons, toVal_nil, List.map_nil, List.sum_nil, List.length_nil, countL]
      apply EvLe.mono
      · (apply EvLe.iteT; apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.lit; omega; rfl)
      · omega
  | cons k ks ih =>
    intro ks' hgk hgk' hf hB
    refine Runs.mk (hΔ _ _ (Δ_joinKids rid)) ?_
    cases ks' with
    | nil =>
      have : joinKids kmax (k :: ks) [] = [] := rfl
      rw [this]
      simp only [toVal_cons, toVal_nil]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteT;
         apply EvLe.isNatT; apply EvLe.var; rfl; rfl; simp; apply EvLe.lit; omega; rfl)
      · omega
    | cons k' ks' =>
      have hgk1 : Good B0 k := hgk k (by simp)
      have hgk1' : Good B0 k' := hgk' k' (by simp)
      have hgL : GoodL B0 ks := GoodL_iff.2 (fun x hx => hgk x (List.mem_cons_of_mem _ hx))
      have hgL' : GoodL B0 ks' := GoodL_iff.2 (fun x hx => hgk' x (List.mem_cons_of_mem _ hx))
      have hlj : (joinC kmax k k').length ≤ X ^ count k := by
        have := joinC_length_le_good (kmax := kmax) hgk1 hgk1'
        rw [hXdef, ← cbound_eq_pow]; exact this
      have hlr : (joinKids kmax ks ks').length ≤ X ^ countL ks := by
        have := joinKids_length_le_good (kmax := kmax) ks ks' hgL hgL'
        rw [hXdef, ← cbound_eq_pow]; exact this
      have hcL : countL (k :: ks) = count k + countL ks := rfl
      have hQ : X ^ countL (k :: ks) = X ^ count k * X ^ countL ks := by rw [hcL, pow_add]
      have hr1 : 1 ≤ X ^ countL ks := Nat.one_le_pow _ _ (by omega)
      have hcnt := count_ge_one k
      have hj1 : X ≤ X ^ count k := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ count k := Nat.pow_le_pow_right (by omega) hcnt
      have hrQ : X ^ countL ks ≤ X ^ countL (k :: ks) := by
        rw [hQ]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hjQ : X ^ count k ≤ X ^ countL (k :: ks) := by
        rw [hQ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hQ256 : 256 ≤ X ^ countL (k :: ks) := le_trans hX256 (le_trans hj1 hjQ)
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hB
      have hBm : 100 * X ^ countL (k :: ks) + 40 ≤ (ks.length + 1) * (100 * X ^ countL (k :: ks) + 40) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hrest := ih ks' (fun x hx => hgk x (List.mem_cons_of_mem _ hx))
        (fun x hx => hgk' x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (by nlinarith [Nat.zero_le (ks.length * (100 * X ^ countL ks + 40)), Nat.zero_le (ks.length * X ^ countL ks)])
      have hJ := hf k (by simp) k' (by simp)
      have hcons : ∀ c ∈ joinC kmax k k', Runs Δ' B fConsAll [toVal (joinKids kmax ks ks'), toVal c]
          (toVal ((joinKids kmax ks ks').map (c :: ·))) (30 * (joinKids kmax ks ks').length + 30) := by
        intro c _
        exact consAll_runs hΔ B _ c (by omega)
      have hfm := flatMap_runs_le hΔ B fConsAll (toVal (joinKids kmax ks ks'))
        (fun c => (joinKids kmax ks ks').map (c :: ·)) (fun _ => 30 * (joinKids kmax ks ks').length + 30)
        (joinC kmax k k') (joinKids kmax ks ks').length (30 * (joinKids kmax ks ks').length + 30)
        (fun c _ => by simp) (fun _ _ => le_refl _) hcons
      have hlit : fConsAll < B := by show 180 < B; omega
      have hJK : joinKids kmax (k :: ks) (k' :: ks') =
          (joinC kmax k k').flatMap (fun c => (joinKids kmax ks ks').map (c :: ·)) := rfl
      rw [hJK]
      simp only [toVal_cons]
      apply EvLe.mono
      · (apply EvLe.iteF; apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.iteF;
         apply EvLe.isNatF; apply EvLe.var; rfl; rfl; rfl; apply EvLe.letE;
         apply Runs.evle ?hargs62518_13 ?hrun62518_13; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.var);
         (on_goal 6 => apply EvLL.cons); (on_goal 6 => apply EvLe.snd);
         (on_goal 6 => apply EvLe.var); (on_goal 8 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => assumption);
         apply Runs.evle ?hargs62518_27 ?hrun62518_27; (on_goal 4 => apply EvLL.cons);
         (on_goal 2 => apply EvLe.lit); (on_goal 4 => apply EvLL.cons);
         (on_goal 4 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
         (on_goal 5 => apply Runs.evle ?hargs62518_33 ?hrun62518_33);
         (on_goal 9 => apply EvLL.cons); (on_goal 7 => apply EvLe.var);
         (on_goal 8 => apply EvLL.cons); (on_goal 8 => apply EvLe.fst);
         (on_goal 8 => apply EvLe.var); (on_goal 10 => apply EvLL.cons);
         (on_goal 10 => apply EvLe.fst); (on_goal 10 => apply EvLe.var);
         (on_goal 12 => exact EvLL.nil); (on_goal 7 => rfl); (on_goal 7 => rfl);
         (on_goal 7 => rfl); (on_goal 7 => assumption); (on_goal 5 => exact EvLL.nil);
         (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl);
         (on_goal 2 => assumption))
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        exact jk_step_arith (Jl := (joinC kmax k k').length) (r := (joinKids kmax ks ks').length)
          (j := X ^ count k) (ρ := X ^ countL ks) (Q := X ^ countL (k :: ks)) (Hk := Hb X R0 s k)
          (Sr := (ks.map (Hb X R0 s)).sum) (m := ks.length) hlj hlr hQ hjQ hrQ hQ256

set_option maxHeartbeats 2000000 in
theorem joinC_runs_aux (B0 : Finset ℕ) (kmax R0 s X : ℕ) (hXdef : X = xb B0.card kmax)
    (hring : RingOK Δ' B rid R0 kmax) (a : CT) :
    ∀ b : CT, Good B0 a → Good B0 b → maxEntry a ≤ kmax → maxEntry b ≤ kmax → sz a ≤ s → sz b ≤ s →
    Hb X R0 s a + 1000 * (s + 1) + 1000 < B →
    Runs Δ' B fJoinC [toVal kmax, toVal a, toVal b] (toVal (joinC kmax a b)) (Hb X R0 s a) := by
  have hX256 : 256 ≤ X := hXdef ▸ xb_ge _ _
  induction a using CT.ind with
  | h S y ks ih =>
    intro b hga hgb hma hmb hsa hsb hB
    obtain ⟨S', y', ks'⟩ := b
    have hcnode : count (node S y ks) = 1 + countL ks := rfl
    have hZ : 1 ≤ (X ^ 3) ^ count (node S y ks) := Nat.one_le_pow _ _ (by positivity)
    have hHb1 : 8000 * (s + 1) ≤ Hb X R0 s (node S y ks) := by
      unfold Hb; nlinarith [Nat.zero_le (count (node S y ks) * R0)]
    have hB1 : 1 < B := by omega
    have hsS := sz_S_le S y ks
    have hsks := sz_ks_le S y ks
    have hcardS := sz_finset_card S
    have hm : ks.length ≤ s := by
      have := length_le_sz ks; omega
    have hjc : joinC kmax (node S y ks) (node S' y' ks') =
        if S = S' ∧ ks.length = ks'.length then
          (joinKids kmax ks ks').flatMap (fun kk => (joinYsL S.card kmax y y').map (fun d => node S d kk))
        else [] := rfl
    by_cases hS : S = S'
    · by_cases hlen : ks.length = ks'.length
      · subst hS
        have hs' : sz ks' < sz (node S y' ks') := sz_ks_le S y' ks'
        have hm' : ks'.length ≤ s := by have := length_le_sz ks'; omega
        obtain ⟨hgk, hmk⟩ := kids_good hga hma
        obtain ⟨hgk', hmk'⟩ := kids_good hgb hmb
        have hy : ∀ x ∈ y, x ≤ kmax := ((maxEntry_le_iff).1 hma).1
        have hy' : ∀ x ∈ y', x ≤ kmax := ((maxEntry_le_iff).1 hmb).1
        have hly := y_length_le hga hma
        have hly' := y_length_le hgb hmb
        have hgL : GoodL B0 ks := GoodL_iff.2 hgk
        have hgL' : GoodL B0 ks' := GoodL_iff.2 hgk'
        have hv : joinC kmax (node S y ks) (node S y' ks') =
            (joinKids kmax ks ks').flatMap (fun kk => (joinYsL S.card kmax y y').map (fun d => node S d kk)) := by
          rw [hjc, if_pos ⟨rfl, hlen⟩]
        have heq := Lib1.eqV_runs_typed (ext1 hΔ) B hB1 S S true (by simp)
        have hl1 := Lib1.length_runs (ext1 hΔ) B ks (by omega)
        have hl2 := Lib1.length_runs (ext1 hΔ) B ks' (by omega)
        have hXk : 4 ^ (2 * kmax + 1) ≤ X := hXdef ▸ xb_ring _ _
        have hXk' : kmax + 1 ≤ X := hXdef ▸ xb_k _ _
        have hX3 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        have hX38 : 8 ≤ X ^ 3 := by omega
        have hHb2 := hb_ge (X := X) (R0 := R0) (s := s) (node S y ks) (by omega)
        have hys := joinYs_runs hΔ B S kmax y y' R0 X hy hy' hXk hXk' (by omega) (hring y y' hy hy' hly hly')
          (by omega)
        have hysl : (joinYsL S.card kmax y y').length ≤ X := by
          have := joinYs_length_le (a := y) (b := y') (c := S.card) (kmax := kmax) (L₁ := kmax) (L₂ := kmax) hy hy'
          have h2 : 4 ^ (kmax + kmax + 1) = 4 ^ (2 * kmax + 1) := by congr 1; omega
          unfold joinYsL; omega
        have hjkl : (joinKids kmax ks ks').length ≤ X ^ countL ks := by
          have := joinKids_length_le_good (kmax := kmax) ks ks' hgL hgL'
          rw [hXdef, ← cbound_eq_pow]; exact this
        have hjk := joinKids_runs_aux hΔ B B0 kmax R0 s X hXdef ks ks' hgk hgk'
          (fun k hk k' hk' => ih k hk k' (hgk k hk) (hgk' k' hk') (hmk k hk) (hmk' k' hk')
            (by have := sz_le_of_mem_kids (S := S) (y := y) hk; omega)
            (by have := sz_le_of_mem_kids (S := S) (y := y') hk'; omega)
            (by
              have h6 : count k ≤ count (node S y ks) := by
                have := count_le_countL_of_mem hk; rw [hcnode]; omega
              have := Hb_mono (X := X) (R0 := R0) (s := s) (by omega) h6
              exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right this _) _) hB))
          (by
            have hsum := sum_Hb_le (X := X) (R0 := R0) (s := s) (by omega) ks
            have hkb := jkb_arith (s + 1) (X ^ 3) (X ^ countL ks) ((X ^ 3) ^ countL ks) (countL ks) R0 ks.length
              ((ks.map (Hb X R0 s)).sum) hX38 (Nat.pow_le_pow_left hX3 _)
              (Nat.one_le_pow _ _ (by omega)) (by omega) (by omega) hsum
            have hHbeq : Hb X R0 s (node S y ks) =
                8000 * (s + 1) * ((X ^ 3) ^ countL ks * X ^ 3) + (1 + countL ks) * R0 := by
              unfold Hb; rw [hcnode, pow_add]; ring
            rw [hHbeq] at hB
            linarith)
        have hmk1 := fun kk (_ : kk ∈ joinKids kmax ks ks') =>
          mapKK_runs hΔ B S (joinYsL S.card kmax y y') kk (by linarith)
        have hfm := flatMap_runs_le hΔ B fMapKK (Val.cons (toVal S) (toVal (joinYsL S.card kmax y y')))
          (fun kk => (joinYsL S.card kmax y y').map (fun d => node S d kk))
          (fun _ => 30 * (joinYsL S.card kmax y y').length + 30) (joinKids kmax ks ks')
          (joinYsL S.card kmax y y').length (30 * (joinYsL S.card kmax y y').length + 30)
          (fun kk _ => by simp) (fun _ _ => le_refl _) hmk1
        have hlit : fMapKK < B := by show 176 < B; omega
        refine Runs.mk (hΔ _ _ (Δ_joinC rid)) ?_
        rw [hv]
        simp only [toVal_ct]
        apply EvLe.mono
        · (apply EvLe.iteT; apply Runs.evle ?hargs68233_1 ?hrun68233_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
           (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption); simp; apply EvLe.iteT; apply EvLe.eq;
           apply Runs.evle ?hargs68233_15 ?hrun68233_15; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => assumption); apply Runs.evle ?hargs68233_23 ?hrun68233_23;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
           rfl; simp [ * ]; apply EvLe.letE; apply Runs.evle ?hargs68233_34 ?hrun68233_34;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.var); (on_goal 6 => apply EvLL.cons);
           (on_goal 6 => apply EvLe.fst); (on_goal 6 => apply EvLe.snd);
           (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons);
           (on_goal 9 => apply EvLe.fst); (on_goal 9 => apply EvLe.snd);
           (on_goal 9 => apply EvLe.var); (on_goal 12 => exact EvLL.nil);
           (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption); apply EvLe.letE;
           apply Runs.evle ?hargs68233_55 ?hrun68233_55; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.var); (on_goal 4 => apply EvLL.cons);
           (on_goal 4 => apply EvLe.snd); (on_goal 4 => apply EvLe.snd);
           (on_goal 4 => apply EvLe.var); (on_goal 7 => apply EvLL.cons);
           (on_goal 7 => apply EvLe.snd); (on_goal 7 => apply EvLe.snd);
           (on_goal 7 => apply EvLe.var); (on_goal 10 => exact EvLL.nil);
           (on_goal 3 => rfl); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption); apply Runs.evle ?hargs68233_71 ?hrun68233_71;
           (on_goal 4 => apply EvLL.cons); (on_goal 2 => apply EvLe.lit);
           (on_goal 4 => apply EvLL.cons); (on_goal 4 => apply EvLe.cons);
           (on_goal 4 => apply EvLe.fst); (on_goal 4 => apply EvLe.var);
           (on_goal 6 => apply EvLe.var); (on_goal 9 => apply EvLL.cons);
           (on_goal 9 => apply EvLe.var); (on_goal 10 => exact EvLL.nil);
           (on_goal 2 => omega); (on_goal 2 => rfl); (on_goal 2 => rfl); (on_goal 2 => rfl);
           (on_goal 2 => rfl); (on_goal 2 => assumption))
        · have hHbeq : Hb X R0 s (node S y ks) =
              8000 * (s + 1) * ((X ^ 3) ^ countL ks * X ^ 3) + (1 + countL ks) * R0 := by
            unfold Hb; rw [hcnode, pow_add]; ring
          rw [hHbeq]
          exact jc_arith (s + 1) (X ^ 3) X (X ^ countL ks) ((X ^ 3) ^ countL ks) (countL ks) R0 S.card ks.length
            ks'.length (joinYsL S.card kmax y y').length (joinKids kmax ks ks').length
            ((ks.map (Hb X R0 s)).sum) (min (sz S) (sz S)) hX3 hX38 (Nat.pow_le_pow_left hX3 _)
            (Nat.one_le_pow _ _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) hysl hjkl
            (sum_Hb_le (X := X) (R0 := R0) (s := s) (by omega) ks)
      · have hv : joinC kmax (node S y ks) (node S' y' ks') = [] := by
          rw [hjc, if_neg (by simp [hlen])]
        have hm' : ks'.length ≤ s := by
          have := sz_ks_le S' y' ks'; have := length_le_sz ks'; omega
        have heq := Lib1.eqV_runs_typed (ext1 hΔ) B hB1 S S' true (by simp [hS])
        have hl1 := Lib1.length_runs (ext1 hΔ) B ks (by omega)
        have hl2 := Lib1.length_runs (ext1 hΔ) B ks' (by omega)
        refine Runs.mk (hΔ _ _ (Δ_joinC rid)) ?_
        rw [hv]
        simp only [toVal_ct, toVal_nil]
        apply EvLe.mono
        · (apply EvLe.iteT; apply Runs.evle ?hargs69497_1 ?hrun69497_1;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.fst);
           (on_goal 3 => apply EvLe.var); (on_goal 5 => apply EvLL.cons);
           (on_goal 5 => apply EvLe.fst); (on_goal 5 => apply EvLe.var);
           (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => rfl);
           (on_goal 3 => assumption); simp; apply EvLe.iteF; apply EvLe.eq;
           apply Runs.evle ?hargs69497_15 ?hrun69497_15; (on_goal 5 => apply EvLL.cons);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.var); (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl);
           (on_goal 3 => assumption); apply Runs.evle ?hargs69497_23 ?hrun69497_23;
           (on_goal 5 => apply EvLL.cons); (on_goal 3 => apply EvLe.snd);
           (on_goal 3 => apply EvLe.snd); (on_goal 3 => apply EvLe.var);
           (on_goal 6 => exact EvLL.nil); (on_goal 3 => rfl); (on_goal 3 => assumption);
           rfl; simp [ * ]; apply EvLe.lit; omega; rfl)
        · have := min_le_left (sz S) (sz S')
          omega
    · have hv : joinC kmax (node S y ks) (node S' y' ks') = [] := by
        rw [hjc, if_neg (by simp [hS])]
      have heq := Lib1.eqV_runs_typed (ext1 hΔ) B hB1 S S' false (by simp [hS])
      refine Runs.mk (hΔ _ _ (Δ_joinC rid)) ?_
      rw [hv]
      simp only [toVal_ct, toVal_nil]
      apply EvLe.mono
      · (apply EvLe.iteF; apply Runs.evle ?hargs69882_1 ?hrun69882_1; (on_goal 5 => apply EvLL.cons);
         (on_goal 3 => apply EvLe.fst); (on_goal 3 => apply EvLe.var);
         (on_goal 5 => apply EvLL.cons); (on_goal 5 => apply EvLe.fst);
         (on_goal 5 => apply EvLe.var); (on_goal 7 => exact EvLL.nil); (on_goal 3 => rfl);
         (on_goal 3 => rfl); (on_goal 3 => assumption); rfl; apply EvLe.lit; omega; rfl)
      · have := min_le_left (sz S) (sz S')
        omega

omit hΔ in
theorem Hb_le_wf {B0 : Finset ℕ} {kmax : ℕ} {a : CT} (ha : a.Wf B0 kmax) (R0 s : ℕ) :
    Hb (xb B0.card kmax) R0 s a ≤ 8000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) + (2 * B0.card + 2) ^ 2 * R0 := by
  have hc : count a ≤ (2 * B0.card + 2) ^ 2 := by
    have := ha.count_le; unfold runBound at this; nlinarith
  have hX : xb B0.card kmax = 2 ^ (4 * (B0.card + kmax + 2)) := by
    unfold xb cbound; congr 1; ring
  have hN : B0.card + 1 ≤ B0.card + kmax + 2 := by omega
  have h2 : (2 * B0.card + 2) ^ 2 ≤ 4 * (B0.card + kmax + 2) ^ 2 := by
    have := Nat.pow_le_pow_left hN 2
    calc (2 * B0.card + 2) ^ 2 = 4 * (B0.card + 1) ^ 2 := by ring
      _ ≤ 4 * (B0.card + kmax + 2) ^ 2 := Nat.mul_le_mul_left _ this
  have h1 : ((xb B0.card kmax) ^ 3) ^ count a ≤ 2 ^ (48 * (B0.card + kmax + 2) ^ 3) := by
    rw [hX, ← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    calc 4 * (B0.card + kmax + 2) * (3 * count a) = (12 * (B0.card + kmax + 2)) * count a := by ring
      _ ≤ (12 * (B0.card + kmax + 2)) * (4 * (B0.card + kmax + 2) ^ 2) :=
          Nat.mul_le_mul_left _ (le_trans hc h2)
      _ = 48 * (B0.card + kmax + 2) ^ 3 := by ring
  unfold Hb
  have h3 := Nat.mul_le_mul_left (8000 * (s + 1)) h1
  have h4 := Nat.mul_le_mul_right R0 hc
  omega

/-- **`joinC` as an F-function**, for well-formed characteristics on the boundary `B0` (entries `≤ kmax`).
`R0` bounds one call of `ringTypList`; `s` bounds the sizes of the inputs.  The cost is
`8000 (s+1) 2^(48 (|B0|+kmax+2)^3) + (2|B0|+2)^2 · R0`. -/
theorem joinC_runs {B0 : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : a.Wf B0 kmax) (hb : b.Wf B0 kmax) (R0 s : ℕ)
    (hring : RingOK Δ' B rid R0 kmax) (hsa : sz a ≤ s) (hsb : sz b ≤ s)
    (hB : 16000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) + (2 * B0.card + 2) ^ 2 * R0 + 2000 * (s + 1) + 2000 < B) :
    Runs Δ' B fJoinC [toVal kmax, toVal a, toVal b] (toVal (joinC kmax a b))
      (8000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) + (2 * B0.card + 2) ^ 2 * R0) := by
  have hle := Hb_le_wf ha R0 s
  have h := joinC_runs_aux hΔ B B0 kmax R0 s (xb B0.card kmax) rfl hring a b ha.good hb.good ha.bounded hb.bounded
    hsa hsb (by
      have hpos := Nat.zero_le ((s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3))
      nlinarith)
  exact h.mono hle

end joinC

end E2

end Lax689794Proofs.Fun

end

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

theorem R0k_ge (k : ℕ) : 6000 * (2 * k + 2) ≤ R0k k := by
  unfold R0k
  have h1 : 0 < (4 ^ (2 * k + 1) + 1) ^ 2 := by positivity
  have h2 : 0 < (4 * k + 3) ^ 2 := by positivity
  have h3 : 1 ≤ (4 ^ (2 * k + 1) + 1) ^ 2 * (4 * k + 3) ^ 2 := Nat.mul_pos h1 h2
  have h4 : 2 * k + 2 ≤ (2 * k + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  generalize (4 ^ (2 * k + 1) + 1) ^ 2 = P at *
  generalize (4 * k + 3) ^ 2 = Q at *
  generalize (2 * k + 2) ^ 2 = R at *
  calc 6000 * (2 * k + 2) ≤ 6000 * R := Nat.mul_le_mul_left _ h4
    _ = 6000 * R * 1 := by ring
    _ ≤ 6000 * R * (P * Q) := Nat.mul_le_mul_left _ h3
    _ = 6000 * R * P * Q := by ring

theorem ringOK_e1 {Δ' : ℕ → Option Tm} (hE : E1C.Δ ⊑ Δ') (B kmax : ℕ) (hB : R0k kmax + 1000 < B) :
    RingOK Δ' B E1C.fRingTypList (R0k kmax) kmax := by
  intro y y' hy hy' hly hly'
  have h0 := R0k_ge kmax
  have h := E1C.ringTypList_runs hE B (by linarith) y y' kmax kmax hy hy' (by linarith)
  refine h.mono ?_
  unfold R0k
  have e1 : kmax + kmax + 1 = 2 * kmax + 1 := by omega
  have e2 : 2 * (kmax + kmax) + 1 + 2 = 4 * kmax + 3 := by omega
  rw [e1, e2]
  have h1 : y.length + 1 ≤ 2 * kmax + 2 := by omega
  have h2 : y'.length + 1 ≤ 2 * kmax + 2 := by omega
  have h3 : (y.length + 1) * (y'.length + 1) ≤ (2 * kmax + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul h1 h2
  have e : 6000 * (y.length + 1) * (y'.length + 1) = 6000 * ((y.length + 1) * (y'.length + 1)) := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3))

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

/-! ## the concrete statements -/

section concrete

variable {Δ' : ℕ → Option Tm} (hΔ : e2Δ E1C.fRingTypList ⊑ Δ') (hE1 : E1.e1Δ ⊑ Δ') (B : ℕ)

include hΔ hE1

/-- **`joinC`**: for `a, b` well-formed over the boundary `B0` with entries `≤ kmax` and sizes `≤ s`, cost
`14000 (s+1) 2^(48 (|B0| + kmax + 2)^3)` (the constant is symbolic; never evaluate it). -/
theorem verified_joinC_runs_e12 {B0 : Finset ℕ} {kmax : ℕ} {a b : CT} (ha : a.Wf B0 kmax) (hb : b.Wf B0 kmax) (s : ℕ)
    (hsa : sz a ≤ s) (hsb : sz b ≤ s)
    (hB : 28000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3) + 2000 * (s + 1) + 2000 + R0k kmax + 1000 < B) :
    Runs Δ' B fJoinC [toVal kmax, toVal a, toVal b] (toVal (joinC kmax a b))
      (14000 * (s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3)) := by
  have hR := join_R0_bound B0.card kmax
  have hpos := Nat.zero_le ((s + 1) * 2 ^ (48 * (B0.card + kmax + 2) ^ 3))
  have hE : 1 ≤ 2 ^ (48 * (B0.card + kmax + 2) ^ 3) := Nat.one_le_two_pow
  have hring := ringOK_e1 (Ext.trans E1.extC hE1) B kmax (by nlinarith)
  have h := joinC_runs hΔ B ha hb (R0k kmax) s hring hsa hsb (by nlinarith)
  refine h.mono ?_
  nlinarith

/-! ### the `Fits` forms: the hypothesis on `B` is `(cost + 2)^2 < B` (what `Fits B v cost` provides) -/

end concrete

end E2

end Lax689794Proofs.Fun

end

end SourceModule68


theorem solution : type_of% @Lax689794Proofs.Fun.E2.verified_joinC_runs_e12 := @Lax689794Proofs.Fun.E2.verified_joinC_runs_e12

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
