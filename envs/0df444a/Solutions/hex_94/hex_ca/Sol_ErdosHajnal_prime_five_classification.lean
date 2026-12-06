-- Prove2me | solution 1 for ErdosHajnal.prime_five_classification
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T02:00:50.35842+00:00
-- url     : https://prove2.me/submissions/72618e03-e602-48d1-947b-93a0e7b1b90c

import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Basic
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph

set_option autoImplicit false

open SimpleGraph

namespace PrimeFiveProof

private def bit5 (m : Nat) (i : Fin 5) : Bool :=
  (m >>> i.val) % 2 == 1

private def countBits5 (m : Nat) : Nat :=
  (List.finRange 5).countP (bit5 m)

private def adj5Raw (mask : Fin 128) (a b : Nat) : Bool :=
  match a, b with
  | 0, 1 => true
  | 0, 2 => true
  | 1, 2 => false
  | 0, 3 => mask.val % 2 == 1
  | 0, 4 => (mask.val >>> 1) % 2 == 1
  | 1, 3 => (mask.val >>> 2) % 2 == 1
  | 1, 4 => (mask.val >>> 3) % 2 == 1
  | 2, 3 => (mask.val >>> 4) % 2 == 1
  | 2, 4 => (mask.val >>> 5) % 2 == 1
  | 3, 4 => (mask.val >>> 6) % 2 == 1
  | _, _ => false

private def adj5 (mask : Fin 128) (i j : Fin 5) : Bool :=
  if i.val < j.val then adj5Raw mask i.val j.val
  else if j.val < i.val then adj5Raw mask j.val i.val
  else false

private def target5Adj (k : Fin 4) (i j : Fin 5) : Bool :=
  match k.val with
  | 0 => i.val + 1 == j.val || j.val + 1 == i.val
  | 1 =>
    let a := min i.val j.val
    let b := max i.val j.val
    (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
    (a == 1 && b == 4) || (a == 2 && b == 4)
  | 2 => (i.val + 1) % 5 == j.val || (j.val + 1) % 5 == i.val
  | _ => i.val != j.val && !(i.val + 1 == j.val || j.val + 1 == i.val)

private def target5Graph (k : Fin 4) : SimpleGraph (Fin 5) :=
  match k with
  | ⟨0, _⟩ => pathGraph 5
  | ⟨1, _⟩ => ErdosHajnal.bullGraph
  | ⟨2, _⟩ => cycleGraph 5
  | ⟨3, _⟩ => (pathGraph 5)ᶜ

private lemma target5Adj_iff (k : Fin 4) (i j : Fin 5) :
    target5Adj k i j = true ↔ (target5Graph k).Adj i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [target5Adj, target5Graph, pathGraph_adj, ErdosHajnal.bullGraph,
          SimpleGraph.fromEdgeSet_adj, SimpleGraph.compl_adj, cycleGraph_adj] <;>
    decide

private inductive Witness5 where
  | mod (m : Nat) : Witness5
  | iso (k : Fin 4) (p0 p1 p2 p3 p4 : Fin 5) : Witness5

private def witness5 (mask : Fin 128) : Witness5 :=
  match mask.val with
  | 0 => Witness5.mod 6
  | 1 => Witness5.mod 6
  | 2 => Witness5.mod 6
  | 3 => Witness5.mod 6
  | 4 => Witness5.mod 15
  | 5 => Witness5.mod 10
  | 6 => Witness5.mod 20
  | 7 => Witness5.mod 10
  | 8 => Witness5.mod 23
  | 9 => Witness5.mod 12
  | 10 => Witness5.mod 18
  | 11 => Witness5.mod 12
  | 12 => Witness5.mod 24
  | 13 => Witness5.iso 1 1 2 0 4 3
  | 14 => Witness5.iso 1 1 2 0 3 4
  | 15 => Witness5.mod 24
  | 16 => Witness5.mod 15
  | 17 => Witness5.mod 12
  | 18 => Witness5.mod 18
  | 19 => Witness5.mod 12
  | 20 => Witness5.mod 6
  | 21 => Witness5.mod 6
  | 22 => Witness5.mod 6
  | 23 => Witness5.mod 6
  | 24 => Witness5.iso 0 2 1 3 4 0
  | 25 => Witness5.mod 12
  | 26 => Witness5.mod 18
  | 27 => Witness5.mod 12
  | 28 => Witness5.mod 9
  | 29 => Witness5.mod 9
  | 30 => Witness5.iso 3 0 4 3 1 2
  | 31 => Witness5.mod 30
  | 32 => Witness5.mod 23
  | 33 => Witness5.mod 10
  | 34 => Witness5.mod 20
  | 35 => Witness5.mod 10
  | 36 => Witness5.iso 0 2 1 3 0 4
  | 37 => Witness5.mod 10
  | 38 => Witness5.mod 20
  | 39 => Witness5.mod 10
  | 40 => Witness5.mod 6
  | 41 => Witness5.mod 6
  | 42 => Witness5.mod 6
  | 43 => Witness5.mod 6
  | 44 => Witness5.mod 17
  | 45 => Witness5.iso 3 0 4 3 2 1
  | 46 => Witness5.mod 17
  | 47 => Witness5.mod 30
  | 48 => Witness5.mod 24
  | 49 => Witness5.iso 1 1 0 2 4 3
  | 50 => Witness5.iso 1 1 0 2 3 4
  | 51 => Witness5.mod 24
  | 52 => Witness5.mod 9
  | 53 => Witness5.mod 9
  | 54 => Witness5.iso 3 0 3 4 1 2
  | 55 => Witness5.mod 30
  | 56 => Witness5.mod 17
  | 57 => Witness5.iso 3 0 3 4 2 1
  | 58 => Witness5.mod 17
  | 59 => Witness5.mod 30
  | 60 => Witness5.mod 6
  | 61 => Witness5.mod 6
  | 62 => Witness5.mod 6
  | 63 => Witness5.mod 6
  | 64 => Witness5.mod 6
  | 65 => Witness5.mod 6
  | 66 => Witness5.mod 6
  | 67 => Witness5.mod 6
  | 68 => Witness5.iso 0 1 2 0 3 4
  | 69 => Witness5.iso 1 1 4 0 2 3
  | 70 => Witness5.mod 18
  | 71 => Witness5.mod 18
  | 72 => Witness5.iso 0 1 2 0 4 3
  | 73 => Witness5.mod 10
  | 74 => Witness5.iso 1 1 4 0 3 2
  | 75 => Witness5.mod 10
  | 76 => Witness5.mod 24
  | 77 => Witness5.mod 10
  | 78 => Witness5.mod 18
  | 79 => Witness5.mod 10
  | 80 => Witness5.iso 0 1 0 2 3 4
  | 81 => Witness5.iso 1 1 0 4 2 3
  | 82 => Witness5.mod 20
  | 83 => Witness5.mod 20
  | 84 => Witness5.mod 6
  | 85 => Witness5.mod 6
  | 86 => Witness5.mod 6
  | 87 => Witness5.mod 6
  | 88 => Witness5.iso 2 0 1 4 3 2
  | 89 => Witness5.iso 3 0 3 2 4 1
  | 90 => Witness5.iso 3 0 2 3 1 4
  | 91 => Witness5.mod 30
  | 92 => Witness5.iso 3 1 4 3 0 2
  | 93 => Witness5.mod 23
  | 94 => Witness5.mod 9
  | 95 => Witness5.mod 9
  | 96 => Witness5.iso 0 1 0 2 4 3
  | 97 => Witness5.mod 12
  | 98 => Witness5.iso 1 1 0 4 3 2
  | 99 => Witness5.mod 12
  | 100 => Witness5.iso 2 0 1 4 2 3
  | 101 => Witness5.iso 3 0 2 3 4 1
  | 102 => Witness5.iso 3 0 3 2 1 4
  | 103 => Witness5.mod 30
  | 104 => Witness5.mod 6
  | 105 => Witness5.mod 6
  | 106 => Witness5.mod 6
  | 107 => Witness5.mod 6
  | 108 => Witness5.iso 3 1 4 3 2 0
  | 109 => Witness5.mod 10
  | 110 => Witness5.mod 15
  | 111 => Witness5.mod 10
  | 112 => Witness5.mod 24
  | 113 => Witness5.mod 12
  | 114 => Witness5.mod 20
  | 115 => Witness5.mod 12
  | 116 => Witness5.iso 3 1 3 4 0 2
  | 117 => Witness5.mod 23
  | 118 => Witness5.mod 9
  | 119 => Witness5.mod 9
  | 120 => Witness5.iso 3 1 3 4 2 0
  | 121 => Witness5.mod 12
  | 122 => Witness5.mod 15
  | 123 => Witness5.mod 12
  | 124 => Witness5.mod 6
  | 125 => Witness5.mod 6
  | 126 => Witness5.mod 6
  | 127 => Witness5.mod 6
  | _ => Witness5.mod 0

private def isModuleBool5 (mask : Fin 128) (m : Nat) : Bool :=
  decide (2 ≤ countBits5 m ∧ countBits5 m ≤ 4) &&
  (List.finRange 5).all fun x =>
    bit5 m x ||
    (List.finRange 5).all (fun y => !bit5 m y || adj5 mask x y) ||
    (List.finRange 5).all (fun y => !bit5 m y || !adj5 mask x y)

private def isIsoBool5 (mask : Fin 128) (k : Fin 4) (f : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all (fun a => (List.finRange 5).all (fun b => decide (f a = f b → a = b))) &&
  (List.finRange 5).all (fun a => (List.finRange 5).all (fun b => adj5 mask a b == target5Adj k (f a) (f b)))

private def checkWitness5 (mask : Fin 128) : Bool :=
  match witness5 mask with
  | .mod m => isModuleBool5 mask m
  | .iso k p0 p1 p2 p3 p4 => isIsoBool5 mask k ![p0, p1, p2, p3, p4]

private theorem all_witness5_ok : ∀ mask : Fin 128, checkWitness5 mask = true := by
  decide

private def pack7 (p0 p1 p2 p3 p4 p5 p6 : Bool) : Nat :=
  (if p0 then 1 else 0) + (if p1 then 2 else 0) + (if p2 then 4 else 0) +
  (if p3 then 8 else 0) + (if p4 then 16 else 0) + (if p5 then 32 else 0) +
  (if p6 then 64 else 0)

private theorem pack7_spec (p0 p1 p2 p3 p4 p5 p6 : Bool) :
    pack7 p0 p1 p2 p3 p4 p5 p6 < 128 ∧
    (pack7 p0 p1 p2 p3 p4 p5 p6 % 2 == 1) = p0 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 1) % 2 == 1) = p1 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 2) % 2 == 1) = p2 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 3) % 2 == 1) = p3 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 4) % 2 == 1) = p4 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 5) % 2 == 1) = p5 ∧
    ((pack7 p0 p1 p2 p3 p4 p5 p6 >>> 6) % 2 == 1) = p6 := by
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;> cases p6 <;> decide

private lemma card_filter_fin5 (p : Fin 5 → Bool) :
    (Finset.univ.filter (fun i : Fin 5 => p i = true)).card = (List.finRange 5).countP p := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange 5).filter p).Nodup := (List.nodup_finRange 5).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp

private lemma isPrimeGraph_comap {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) (e : V ≃ W) (hprime : ErdosHajnal.IsPrimeGraph H) :
    ErdosHajnal.IsPrimeGraph (H.comap e) := by
  intro M hM
  let M' : Finset W := M.map e.toEmbedding
  have hM' : ErdosHajnal.IsModule H M' := by
    intro x hx
    have hx' : e.symm x ∉ M := by
      intro hmem
      apply hx
      exact Finset.mem_map.mpr ⟨e.symm x, hmem, e.apply_symm_apply x⟩
    rcases hM (e.symm x) hx' with hAll | hNone
    · left
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hadj := hAll z hz
      simpa using hadj
    · right
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
      have hadj := hNone z hz
      simpa using hadj
  rcases hprime M' hM' with hEmpty | hUniv | hCard
  · left
    ext v
    have : e v ∉ M' := by simp [hEmpty]
    simpa [M'] using this
  · right; left
    ext v
    have : e v ∈ M' := by simp [hUniv]
    simpa [M'] using this
  · right; right
    simpa [M'] using hCard

private lemma normalized_prime5 (G : SimpleGraph (Fin 5))
    (hprime : ErdosHajnal.IsPrimeGraph G)
    (h01 : G.Adj 0 1) (h02 : G.Adj 0 2) (h12 : ¬ G.Adj 1 2) :
    Nonempty (G ≃g pathGraph 5) ∨ Nonempty (G ≃g ErdosHajnal.bullGraph) ∨
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g (pathGraph 5)ᶜ) := by
  classical
  let p0 : Bool := decide (G.Adj 0 3)
  let p1 : Bool := decide (G.Adj 0 4)
  let p2 : Bool := decide (G.Adj 1 3)
  let p3 : Bool := decide (G.Adj 1 4)
  let p4 : Bool := decide (G.Adj 2 3)
  let p5 : Bool := decide (G.Adj 2 4)
  let p6 : Bool := decide (G.Adj 3 4)
  obtain ⟨hlt, hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := pack7_spec p0 p1 p2 p3 p4 p5 p6
  let mask : Fin 128 := ⟨pack7 p0 p1 p2 p3 p4 p5 p6, hlt⟩
  have hadj : ∀ i j : Fin 5, G.Adj i j ↔ adj5 mask i j = true := by
    have hbit : ∀ i j : Fin 5, (i.val < j.val) → (G.Adj i j ↔ adj5Raw mask i.val j.val = true) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals simp [adj5Raw, mask, h01, h02, h12, hb0, hb1, hb2, hb3, hb4, hb5, hb6,
                      p0, p1, p2, p3, p4, p5, p6]
    intro i j
    unfold adj5
    split_ifs with h1 h2
    · exact hbit i j h1
    · rw [G.adj_comm]; exact hbit j i h2
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      simp
  have hok := all_witness5_ok mask
  unfold checkWitness5 at hok
  cases hw : witness5 mask with
  | mod m =>
    rw [hw] at hok
    unfold isModuleBool5 at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
               forall_const, Bool.or_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨hc2, hc4⟩, hmod⟩
    let M : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => bit5 m i = true)
    have hMcard : M.card = countBits5 m := card_filter_fin5 (bit5 m)
    have hMmod : ErdosHajnal.IsModule G M := by
      intro x hx
      have hxf : bit5 m x = false := by
        cases hbx : bit5 m x with
        | false => rfl
        | true => exfalso; exact hx (by simp [M, hbx])
      rcases hmod x with (h1 | hAll) | hNone
      · simp [hxf] at h1
      · left
        intro y hy
        have hby : bit5 m y = true := (Finset.mem_filter.mp hy).2
        rcases hAll y with hnot | htrue
        · simp [hby] at hnot
        · exact (hadj x y).mpr htrue
      · right
        intro y hy
        have hby : bit5 m y = true := (Finset.mem_filter.mp hy).2
        rcases hNone y with hnot | hfalse
        · simp [hby] at hnot
        · intro hxy
          have := (hadj x y).mp hxy
          simp [hfalse] at this
    rcases hprime M hMmod with hE | hU | h1
    · rw [hE] at hMcard; simp at hMcard; omega
    · rw [hU] at hMcard; simp at hMcard; omega
    · omega
  | iso k p0 p1 p2 p3 p4 =>
    rw [hw] at hok
    unfold isIsoBool5 at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
               decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨hinj, hmap⟩
    let f : Fin 5 → Fin 5 := ![p0, p1, p2, p3, p4]
    have hfi : Function.Injective f := fun a b hab => hinj a b hab
    let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
    let iso : G ≃g target5Graph k := {
      toEquiv := e
      map_rel_iff' := by
        intro a b
        rw [← target5Adj_iff k (e a) (e b), hadj a b]
        change target5Adj k (f a) (f b) = true ↔ adj5 mask a b = true
        rw [hmap a b]
    }
    fin_cases k
    · exact Or.inl ⟨iso⟩
    · exact Or.inr (Or.inl ⟨iso⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨iso⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨iso⟩))

private lemma prime5_fin5 (G : SimpleGraph (Fin 5)) (hprime : ErdosHajnal.IsPrimeGraph G) :
    Nonempty (G ≃g pathGraph 5) ∨ Nonempty (G ≃g ErdosHajnal.bullGraph) ∨
      Nonempty (G ≃g cycleGraph 5) ∨ Nonempty (G ≃g (pathGraph 5)ᶜ) := by
  classical
  have hedge : ∃ u v : Fin 5, G.Adj u v := by
    by_contra hno
    push Not at hno
    let M : Finset (Fin 5) := {0, 1}
    have hM : ErdosHajnal.IsModule G M := by
      intro x _
      right
      intro y _
      exact hno x y
    rcases hprime M hM with hE | hU | h1
    · have : (0 : Fin 5) ∈ M := by simp [M]
      rw [hE] at this; exact Finset.notMem_empty 0 this
    · have : (2 : Fin 5) ∈ M := by rw [hU]; exact Finset.mem_univ 2
      simp [M] at this
    · have : M.card = 2 := by decide
      omega
  obtain ⟨u, v, huv⟩ := hedge
  have huv_ne : u ≠ v := huv.ne
  have hnotmod : ¬ ErdosHajnal.IsModule G {u, v} := by
    intro hmod
    rcases hprime {u, v} hmod with hE | hU | h1
    · have : u ∈ ({u, v} : Finset (Fin 5)) := by simp
      rw [hE] at this; exact Finset.notMem_empty u this
    · have hcard : ({u, v} : Finset (Fin 5)).card = 2 := Finset.card_pair huv_ne
      rw [hU] at hcard; simp at hcard
    · have hcard : ({u, v} : Finset (Fin 5)).card = 2 := Finset.card_pair huv_ne
      omega
  unfold ErdosHajnal.IsModule at hnotmod
  push Not at hnotmod
  obtain ⟨w, hw_notmem, ⟨y1, hy1, hwy1⟩, ⟨y2, hy2, hwy2⟩⟩ := hnotmod
  have hwu : w ≠ u := fun h => hw_notmem (by simp [h])
  have hwv : w ≠ v := fun h => hw_notmem (by simp [h])
  have htriple : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ ¬ G.Adj b c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
    rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
    · rw [h1] at hwy1; rw [h2] at hwy2; exact (hwy1 hwy2).elim
    · rw [h1] at hwy1; rw [h2] at hwy2
      exact ⟨v, u, w, huv_ne.symm, hwv.symm, hwu.symm, huv.symm, hwy2.symm, fun h => hwy1 h.symm⟩
    · rw [h1] at hwy1; rw [h2] at hwy2
      exact ⟨u, v, w, huv_ne, hwu.symm, hwv.symm, huv, hwy2.symm, fun h => hwy1 h.symm⟩
    · rw [h1] at hwy1; rw [h2] at hwy2; exact (hwy1 hwy2).elim
  obtain ⟨a, b, c, hab, hac, hbc, hadj_ab, hadj_ac, hnadj_bc⟩ := htriple
  let S : Finset (Fin 5) := {a, b, c}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hRcard : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  obtain ⟨d, e, hde, hR⟩ := Finset.card_eq_two.mp hRcard
  have hd_not : d ∉ S := by
    have : d ∈ Finset.univ \ S := by rw [hR]; simp
    exact (Finset.mem_sdiff.mp this).2
  have he_not : e ∉ S := by
    have : e ∈ Finset.univ \ S := by rw [hR]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hda : d ≠ a := fun h => hd_not (by simp [S, h])
  have hdb : d ≠ b := fun h => hd_not (by simp [S, h])
  have hdc : d ≠ c := fun h => hd_not (by simp [S, h])
  have hea : e ≠ a := fun h => he_not (by simp [S, h])
  have heb : e ≠ b := fun h => he_not (by simp [S, h])
  have hec : e ≠ c := fun h => he_not (by simp [S, h])
  let f : Fin 5 → Fin 5 := ![a, b, c, d, e]
  have hfi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first | rfl | exact (hab hij).elim | exact (hac hij).elim | exact (hbc hij).elim |
              exact (hda hij.symm).elim | exact (hdb hij.symm).elim | exact (hdc hij.symm).elim |
              exact (hea hij.symm).elim | exact (heb hij.symm).elim | exact (hec hij.symm).elim |
              exact (hde hij).elim | exact (hab hij.symm).elim | exact (hac hij.symm).elim |
              exact (hbc hij.symm).elim | exact (hda hij).elim | exact (hdb hij).elim |
              exact (hdc hij).elim | exact (hea hij).elim | exact (heb hij).elim |
              exact (hec hij).elim | exact (hde hij.symm).elim
  let eqv : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  let G' : SimpleGraph (Fin 5) := G.comap eqv
  have hiso : G ≃g G' := ({
    toEquiv := eqv
    map_rel_iff' := fun {_ _} => Iff.rfl
  } : G' ≃g G).symm
  have hprime' : ErdosHajnal.IsPrimeGraph G' := isPrimeGraph_comap G eqv hprime
  have h01' : G'.Adj 0 1 := hadj_ab
  have h02' : G'.Adj 0 2 := hadj_ac
  have h12' : ¬ G'.Adj 1 2 := hnadj_bc
  rcases normalized_prime5 G' hprime' h01' h02' h12' with h1 | h2 | h3 | h4
  · obtain ⟨i⟩ := h1; exact Or.inl ⟨hiso.trans i⟩
  · obtain ⟨i⟩ := h2; exact Or.inr (Or.inl ⟨hiso.trans i⟩)
  · obtain ⟨i⟩ := h3; exact Or.inr (Or.inr (Or.inl ⟨hiso.trans i⟩))
  · obtain ⟨i⟩ := h4; exact Or.inr (Or.inr (Or.inr ⟨hiso.trans i⟩))

theorem prime_five_checked {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 5) (hprime : ErdosHajnal.IsPrimeGraph H) :
    Nonempty (H ≃g pathGraph 5) ∨ Nonempty (H ≃g ErdosHajnal.bullGraph) ∨
      Nonempty (H ≃g cycleGraph 5) ∨ Nonempty (H ≃g (pathGraph 5)ᶜ) := by
  let e : Fin 5 ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let G : SimpleGraph (Fin 5) := H.comap e
  have hiso : H ≃g G := ({
    toEquiv := e
    map_rel_iff' := fun {_ _} => Iff.rfl
  } : G ≃g H).symm
  have hprimeG : ErdosHajnal.IsPrimeGraph G := isPrimeGraph_comap H e hprime
  rcases prime5_fin5 G hprimeG with h1 | h2 | h3 | h4
  · obtain ⟨i⟩ := h1; exact Or.inl ⟨hiso.trans i⟩
  · obtain ⟨i⟩ := h2; exact Or.inr (Or.inl ⟨hiso.trans i⟩)
  · obtain ⟨i⟩ := h3; exact Or.inr (Or.inr (Or.inl ⟨hiso.trans i⟩))
  · obtain ⟨i⟩ := h4; exact Or.inr (Or.inr (Or.inr ⟨hiso.trans i⟩))

end PrimeFiveProof

namespace ErdosHajnal

theorem _root_.solution {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 5) (hprime : IsPrimeGraph H) :
    Nonempty (H ≃g pathGraph 5) ∨ Nonempty (H ≃g bullGraph) ∨
      Nonempty (H ≃g cycleGraph 5) ∨ Nonempty (H ≃g (pathGraph 5)ᶜ) :=
  PrimeFiveProof.prime_five_checked H hcard hprime

end ErdosHajnal
