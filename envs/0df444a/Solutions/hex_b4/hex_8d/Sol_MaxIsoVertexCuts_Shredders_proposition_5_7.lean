-- Prove2me | solution 1 for MaxIsoVertexCuts.Shredders.proposition_5_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:55:19.731154+00:00
-- url     : https://prove2.me/submissions/9053ef0b-27ab-4820-b046-d0e6ce135399

import Definitions.hex_38.hex_38.Def_MaxIsoVertexCuts_Shredders_CollectionTargets

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Comp

variable {n : ℕ}

theorem mem_components (G : SimpleGraph (Fin n)) (S D : VSet n) :
    D ∈ components G S ↔ HypRecov.IsCompOf G S D := by
  simp [components]

/-- a connected induced set is closed under reachability -/
theorem closed_of_conn (G : SimpleGraph (Fin n)) (S D D' : VSet n)
    (hD : HypRecov.IsCompOf G S D) (hD' : HypRecov.IsCompOf G S D') (x : Fin n)
    (hxD : x ∈ D) (hxD' : x ∈ D') : D ⊆ D' := by
  intro y hy
  have hconn := hD.2.1
  have hr : (G.induce (D : Set (Fin n))).Reachable ⟨x, hxD⟩ ⟨y, hy⟩ := hconn.preconnected _ _
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have : ∀ z : (D : Set (Fin n)),
      Relation.ReflTransGen (G.induce (D : Set (Fin n))).Adj ⟨x, hxD⟩ z → z.1 ∈ D' := by
    intro z hz
    induction hz with
    | refl => exact hxD'
    | @tail b c _ hbc ih =>
      have hadj : G.Adj b.1 c.1 := hbc
      rcases hD'.2.2 b.1 ih c.1 hadj with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.1 hD.1 c.2)
  exact this ⟨y, hy⟩ hr

theorem comp_disjoint (G : SimpleGraph (Fin n)) (S D D' : VSet n)
    (hD : HypRecov.IsCompOf G S D) (hD' : HypRecov.IsCompOf G S D') (hne : D ≠ D') :
    Disjoint D D' := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hne (Finset.Subset.antisymm (closed_of_conn G S D D' hD hD' x hx hx')
    (closed_of_conn G S D' D hD' hD x hx' hx))

theorem exists_comp (G : SimpleGraph (Fin n)) (S : VSet n) (v : Fin n) (hv : v ∉ S) :
    ∃ D, HypRecov.IsCompOf G S D ∧ v ∈ D := by
  let D : VSet n := Finset.univ.filter fun y => ∃ hy : y ∉ S,
    (G.induce ((Finset.univ \ S : VSet n) : Set (Fin n))).Reachable
      ⟨v, by simpa using hv⟩ ⟨y, by simpa using hy⟩
  have hvD : v ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, SimpleGraph.Reachable.refl _⟩
  refine ⟨D, ⟨?_, ?_, ?_⟩, hvD⟩
  · rw [Finset.disjoint_left]
    intro y hy hyS
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.1 hyS
  · -- connected
    haveI : Nonempty (D : Set (Fin n)) := ⟨⟨v, hvD⟩⟩
    have key : ∀ y (hy : y ∈ D), (G.induce (D : Set (Fin n))).Reachable ⟨v, hvD⟩ ⟨y, hy⟩ := by
      intro y hy
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨hyS, hr⟩ := hy
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      have : ∀ z : ((Finset.univ \ S : VSet n) : Set (Fin n)),
          Relation.ReflTransGen (G.induce ((Finset.univ \ S : VSet n) : Set (Fin n))).Adj
            ⟨v, by simpa using hv⟩ z →
          ∃ hz : z.1 ∈ D, (G.induce (D : Set (Fin n))).Reachable ⟨v, hvD⟩ ⟨z.1, hz⟩ := by
        intro z hz
        induction hz with
        | refl => exact ⟨hvD, SimpleGraph.Reachable.refl _⟩
        | @tail b c hbs hbc ih =>
          obtain ⟨hb, hrb⟩ := ih
          have hc : c.1 ∈ D := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simpa using c.2, ?_⟩
            rw [SimpleGraph.reachable_iff_reflTransGen]
            exact Relation.ReflTransGen.tail hbs hbc
          refine ⟨hc, hrb.trans ?_⟩
          exact SimpleGraph.Adj.reachable (show (G.induce (D : Set (Fin n))).Adj ⟨b.1, hb⟩ ⟨c.1, hc⟩ from hbc)
      exact (this ⟨y, by simpa using hyS⟩ hr).2
    exact ⟨fun a b => (key a.1 a.2).symm.trans (key b.1 b.2)⟩
  · intro u hu x hadj
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · left
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨huS, hr⟩ := hu
      refine ⟨hxS, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact (show G.Adj u x from hadj)

end MaxIsoVertexCuts.Shredders.Dev.Comp
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Cuts

open Dev.Comp

variable {n : ℕ}

structure Fam (G : SimpleGraph (Fin n)) (S : VSet n) (d : ℕ) (f : ℕ → VSet n) : Prop where
  comp : ∀ k, k < d → HypRecov.IsCompOf G S (f k)
  inj : ∀ i j, i < d → j < d → f i = f j → i = j
  cover : ∀ v, v ∉ S → ∃ k, k < d ∧ v ∈ f k

theorem Fam.disj {G : SimpleGraph (Fin n)} {S : VSet n} {d : ℕ} {f : ℕ → VSet n}
    (h : Fam G S d f) {i j : ℕ} (hi : i < d) (hj : j < d) (hij : i ≠ j) : Disjoint (f i) (f j) :=
  comp_disjoint G S _ _ (h.comp i hi) (h.comp j hj) (fun e => hij (h.inj i j hi hj e))

def cutFor (S : VSet n) (d : ℕ) (f : ℕ → VSet n) (I : Finset ℕ) : Cut n :=
  ⟨I.biUnion f, S, ((Finset.range d) \ I).biUnion f⟩

theorem cutFor_isCut {G : SimpleGraph (Fin n)} {S : VSet n} {d : ℕ} {f : ℕ → VSet n}
    (h : Fam G S d f) {I : Finset ℕ} (hI : I ⊆ Finset.range d) : IsCut G (cutFor S d f I) := by
  have hS : ∀ k, k < d → ∀ v ∈ f k, v ∉ S := fun k hk v hv hvS =>
    Finset.disjoint_left.1 (h.comp k hk).1 hv hvS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hvS
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.1 hv
    exact hS k (Finset.mem_range.1 (hI hk)) v hvk hvS
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨k, hk, hvk⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.1 hv'
    rw [Finset.mem_sdiff] at hm
    have hkm : k ≠ m := fun e => hm.2 (e ▸ hk)
    exact Finset.disjoint_left.1 (h.disj (Finset.mem_range.1 (hI hk)) (Finset.mem_range.1 hm.1) hkm) hvk hvm
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.1 hv'
    exact hS m (Finset.mem_range.1 (Finset.mem_sdiff.1 hm).1) v hvm hv
  · ext v
    simp only [cutFor, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvS : v ∈ S
    · exact Or.inl (Or.inr hvS)
    · obtain ⟨k, hk, hvk⟩ := h.cover v hvS
      by_cases hkI : k ∈ I
      · exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨k, hkI, hvk⟩))
      · exact Or.inr (Finset.mem_biUnion.2 ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hk, hkI⟩, hvk⟩)
  · intro u hu v hv hadj
    obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.1 hv
    rw [Finset.mem_sdiff] at hm
    have hkm : k ≠ m := fun e => hm.2 (e ▸ hk)
    have hk' := Finset.mem_range.1 (hI hk)
    rcases (h.comp k hk').2.2 u huk v hadj with h1 | h1
    · exact Finset.disjoint_left.1 (h.disj hk' (Finset.mem_range.1 hm.1) hkm) h1 hvm
    · exact hS m (Finset.mem_range.1 hm.1) v hvm h1

theorem card_L {G : SimpleGraph (Fin n)} {S : VSet n} {d : ℕ} {f : ℕ → VSet n}
    (h : Fam G S d f) {I : Finset ℕ} (hI : I ⊆ Finset.range d) :
    (cutFor S d f I).L.card = ∑ k ∈ I, (f k).card := by
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact h.disj (Finset.mem_range.1 (hI hi)) (Finset.mem_range.1 (hI hj)) hij

theorem card_R {G : SimpleGraph (Fin n)} {S : VSet n} {d : ℕ} {f : ℕ → VSet n}
    (h : Fam G S d f) (I : Finset ℕ) :
    (cutFor S d f I).R.card = ∑ k ∈ (Finset.range d) \ I, (f k).card := by
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact h.disj (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1)
    (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1) hij

theorem standard {G : SimpleGraph (Fin n)} {S : VSet n} {d : ℕ} {f : ℕ → VSet n}
    (h : Fam G S d f) (hSh : IsShredder G S) {I : Finset ℕ} (hI : I ⊆ Finset.range d)
    (hcard : 2 ≤ I.card)
    (hle : ∑ k ∈ I, (f k).card ≤ 2 * ∑ k ∈ (Finset.range d) \ I, (f k).card) :
    Standard G (cutFor S d f I) := by
  refine ⟨cutFor_isCut h hI, hSh, ?_, ?_⟩
  · -- two components of G[L]
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    have hcomp : ∀ k ∈ I, f k ∈ components G (Finset.univ \ (cutFor S d f I).L) := by
      intro k hk
      rw [mem_components]
      have hk' := Finset.mem_range.1 (hI hk)
      obtain ⟨hd, hc, hcl⟩ := h.comp k hk'
      refine ⟨?_, hc, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv hv'
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
        exact hv' (Finset.mem_biUnion.2 ⟨k, hk, hv⟩)
      · intro u hu v hadj
        rcases hcl u hu v hadj with h1 | h1
        · exact Or.inl h1
        · right
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hvL
          obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.1 hvL
          exact Finset.disjoint_left.1 (h.comp m (Finset.mem_range.1 (hI hm))).1 hvm h1
    have hne : f a ≠ f b := fun e => hab (h.inj a b (Finset.mem_range.1 (hI ha))
      (Finset.mem_range.1 (hI hb)) e)
    exact Finset.one_lt_card.2 ⟨f a, hcomp a ha, f b, hcomp b hb, hne⟩
  · show (cutFor S d f I).L.card ≤ 2 * (cutFor S d f I).R.card
    rw [card_L h hI, card_R h]
    exact hle

end MaxIsoVertexCuts.Shredders.Dev.Cuts
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.P57

open Dev.Comp Dev.Cuts

variable {n : ℕ}

def fam (ds : List (VSet n)) (k : ℕ) : VSet n := ds.getD k ∅

theorem getElem!_eq (ds : List (VSet n)) (k : ℕ) : ds[k]! = fam ds k := by
  simp only [fam, getElem!_def, List.getD_eq_getElem?_getD]
  cases ds[k]? <;> rfl

theorem exists_sorted (G : SimpleGraph (Fin n)) (S : VSet n) (hS : IsShredder G S) :
    ∃ ds : List (VSet n), ds.Nodup ∧ ds.toFinset = components G S ∧
      ds.Pairwise (fun C D => C.card ≤ D.card) ∧ 3 ≤ ds.length := by
  let r : VSet n → VSet n → Prop := fun a b => a.card ≤ b.card
  haveI : IsTotal (VSet n) r := ⟨fun a b => le_total a.card b.card⟩
  haveI : IsTrans (VSet n) r := ⟨fun a b c => le_trans⟩
  let ds := List.insertionSort r (components G S).toList
  have hperm : ds.Perm (components G S).toList := List.perm_insertionSort r _
  refine ⟨ds, hperm.nodup_iff.2 (Finset.nodup_toList _), ?_, List.pairwise_insertionSort r _, ?_⟩
  · ext D
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  · rw [hperm.length_eq, Finset.length_toList]
    exact hS

theorem fam_ok (G : SimpleGraph (Fin n)) (S : VSet n) (ds : List (VSet n)) (hnd : ds.Nodup)
    (hfin : ds.toFinset = components G S) :
    Fam G S ds.length (fam ds) := by
  have hmem : ∀ D, D ∈ ds ↔ HypRecov.IsCompOf G S D := by
    intro D
    rw [← List.mem_toFinset, hfin, mem_components]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have : fam ds k = ds[k] := by simp [fam, hk]
    rw [this]
    exact (hmem _).1 (List.getElem_mem hk)
  · intro i j hi hj hij
    have e1 : fam ds i = ds[i] := by simp [fam, hi]
    have e2 : fam ds j = ds[j] := by simp [fam, hj]
    rw [e1, e2] at hij
    exact (hnd.getElem_inj_iff).1 hij
  · intro v hv
    obtain ⟨D, hD, hvD⟩ := exists_comp G S v hv
    obtain ⟨k, hk, hkD⟩ := List.mem_iff_getElem.1 ((hmem D).2 hD)
    refine ⟨k, hk, ?_⟩
    have : fam ds k = ds[k] := by simp [fam, hk]
    rw [this, hkD]
    exact hvD

theorem fam_mono (ds : List (VSet n)) (hp : ds.Pairwise (fun C D => C.card ≤ D.card)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < ds.length) : (fam ds i).card ≤ (fam ds j).card := by
  have hi : i < ds.length := lt_of_le_of_lt hij hj
  have e1 : fam ds i = ds[i] := by simp [fam, hi]
  have e2 : fam ds j = ds[j] := by simp [fam, hj]
  rw [e1, e2]
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 hp) i j hi hj hlt

end MaxIsoVertexCuts.Shredders.Dev.P57
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.P57b

open Dev.Comp Dev.Cuts

variable {n : ℕ}

theorem cuts_exist (G : SimpleGraph (Fin n)) (S : VSet n) (hSh : IsShredder G S) (e : ℕ)
    (f : ℕ → VSet n) (hF : Fam G S (e + 3) f)
    (hmono : ∀ i j, i ≤ j → j < e + 3 → (f i).card ≤ (f j).card)
    (hpos : ∀ k, k < e + 3 → 0 < (f k).card) :
    (∃ c : Cut n, Standard G c ∧ c.S = S ∧ c.L = (Finset.range (e + 2)).biUnion f) ∨
    (∃ cs : List (Cut n), cs.length = e + 2 ∧ (∀ c ∈ cs, Standard G c ∧ c.S = S) ∧
      ∀ i (hi : i < cs.length), f i ⊆ (cs[i]).L ∧ 3 * (f i).card ≤ 2 * (cs[i]).L.card) := by
  have hrange : Finset.range (e + 3) \ Finset.range (e + 2) = {e + 2} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]; omega
  by_cases hcase : 2 * ∑ k ∈ Finset.range (e + 1), (f k).card < (f (e + 1)).card
  · left
    refine ⟨cutFor S (e + 3) f (Finset.range (e + 2)), ?_, rfl, rfl⟩
    have hI : Finset.range (e + 2) ⊆ Finset.range (e + 3) := Finset.range_subset_range.2 (by omega)
    refine standard hF hSh hI (by simp) ?_
    rw [hrange, Finset.sum_singleton, Finset.sum_range_succ]
    have := hmono (e + 1) (e + 2) (by omega) (by omega)
    omega
  · right
    have hcase' : (f (e + 1)).card ≤ 2 * ∑ k ∈ Finset.range (e + 1), (f k).card := not_lt.1 hcase
    obtain ⟨b, hb⟩ : ∃ b, b = (f (e + 1)).card := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = (f (e + 2)).card := ⟨_, rfl⟩
    have hbc : b ≤ c := by rw [hb, hc]; exact hmono (e + 1) (e + 2) (by omega) (by omega)
    have hbpos : 0 < b := by rw [hb]; exact hpos (e + 1) (by omega)
    obtain ⟨j, hj, hje, hj3⟩ : ∃ j, b ≤ 2 * ∑ h ∈ Finset.Ico j (e + 1), (f h).card ∧ j ≤ e ∧
        2 * ∑ h ∈ Finset.Ico (j + 1) (e + 1), (f h).card < b := by
      let P : ℕ → Prop := fun m => b ≤ 2 * ∑ h ∈ Finset.Ico m (e + 1), (f h).card
      have hP0 : P 0 := by
        show b ≤ 2 * ∑ h ∈ Finset.Ico 0 (e + 1), (f h).card
        have : Finset.Ico 0 (e + 1) = Finset.range (e + 1) := (Finset.range_eq_Ico (e + 1)).symm
        rw [this, hb]; exact hcase'
      have hspec : P (Nat.findGreatest P e) := Nat.findGreatest_spec (P := P) (Nat.zero_le e) hP0
      refine ⟨Nat.findGreatest P e, hspec, Nat.findGreatest_le e, ?_⟩
      by_cases hje' : Nat.findGreatest P e + 1 ≤ e
      · have : ¬ P (Nat.findGreatest P e + 1) :=
          Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hje'
        exact not_le.1 (show ¬ b ≤ 2 * ∑ h ∈ Finset.Ico (Nat.findGreatest P e + 1) (e + 1), (f h).card from this)
      · have h0 : Nat.findGreatest P e = e := by have := Nat.findGreatest_le (P := P) e; omega
        rw [h0]
        simp; exact hbpos
    have hSj : ∑ h ∈ Finset.Ico j (e + 1), (f h).card ≤ b := by
      by_cases hjj : j + 1 ≤ e
      · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        have h1 : (f j).card ≤ ∑ h ∈ Finset.Ico (j + 1) (e + 1), (f h).card :=
          (hmono j (j + 1) (by omega) (by omega)).trans
            (Finset.single_le_sum (f := fun h => (f h).card) (fun _ _ => Nat.zero_le _)
              (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩))
        omega
      · have : j = e := by omega
        subst this
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
        rw [hb]
        exact hmono j (j + 1) (by omega) (by omega)
    let I : ℕ → Finset ℕ := fun k => if k < e + 1 then {k, e + 1} else Finset.Ico j (e + 2)
    have hIsub : ∀ k, I k ⊆ Finset.range (e + 3) := by
      intro k x hx
      simp only [I] at hx
      split_ifs at hx with hk
      · simp at hx; simp; omega
      · simp at hx; simp; omega
    have hrest : ∀ k, c ≤ ∑ h ∈ (Finset.range (e + 3)) \ I k, (f h).card := by
      intro k
      have hmem : e + 2 ∈ (Finset.range (e + 3)) \ I k := by
        simp only [I]
        split_ifs with hk
        · simp; omega
        · simp
      rw [hc]
      exact Finset.single_le_sum (f := fun h => (f h).card) (fun _ _ => Nat.zero_le _) hmem
    have hIsum : ∀ k, k < e + 2 → ∑ h ∈ I k, (f h).card ≤ 2 * c := by
      intro k hk
      by_cases hk1 : k < e + 1
      · simp only [I, if_pos hk1]
        rw [Finset.sum_pair (by omega)]
        have h1 : (f k).card ≤ c := by rw [hc]; exact hmono k (e + 2) (by omega) (by omega)
        have h2 : (f (e + 1)).card = b := hb.symm
        omega
      · simp only [I, if_neg hk1]
        rw [Finset.sum_Ico_succ_top (by omega)]
        have h2 : (f (e + 1)).card = b := hb.symm
        omega
    have hIcard : ∀ k, k < e + 2 → 2 ≤ (I k).card := by
      intro k hk
      by_cases hk1 : k < e + 1
      · simp only [I, if_pos hk1]
        rw [Finset.card_pair (by omega)]
      · simp only [I, if_neg hk1]
        rw [Nat.card_Ico]; omega
    refine ⟨(List.range (e + 2)).map (fun k => cutFor S (e + 3) f (I k)), by simp, ?_, ?_⟩
    · intro cc hcc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcc
      have hk' := List.mem_range.1 hk
      refine ⟨standard hF hSh (hIsub k) (hIcard k hk') ?_, rfl⟩
      have := hrest k
      have := hIsum k hk'
      omega
    · intro i hi
      have hi' : i < e + 2 := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      have hmemI : i ∈ I i := by
        simp only [I]
        split_ifs with hk1
        · simp
        · simp; omega
      refine ⟨?_, ?_⟩
      · exact Finset.subset_biUnion_of_mem f hmemI
      · show 3 * (f i).card ≤ 2 * (cutFor S (e + 3) f (I i)).L.card
        rw [card_L hF (hIsub i)]
        by_cases hk1 : i < e + 1
        · simp only [I, if_pos hk1]
          rw [Finset.sum_pair (by omega)]
          have h1 : (f i).card ≤ b := by rw [hb]; exact hmono i (e + 1) (by omega) (by omega)
          have h2 : (f (e + 1)).card = b := hb.symm
          omega
        · have hie : i = e + 1 := by omega
          subst hie
          simp only [I, if_neg hk1]
          rw [Finset.sum_Ico_succ_top (by omega)]
          have h2 : (f (e + 1)).card = b := hb.symm
          omega

end MaxIsoVertexCuts.Shredders.Dev.P57b
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.P57c

open Dev.Comp Dev.Cuts Dev.P57 Dev.P57b

variable {n : ℕ}

theorem dropLast_eq (ds : List (VSet n)) (e : ℕ) (hd : ds.length = e + 3) :
    ds.dropLast.toFinset.biUnion id = (Finset.range (e + 2)).biUnion (fam ds) := by
  have : ds.dropLast.toFinset = (Finset.range (e + 2)).image (fam ds) := by
    ext D
    rw [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
      have hi' : i < e + 2 := by simpa [hd] using hi
      refine ⟨i, Finset.mem_range.2 hi', ?_⟩
      have h3 : i < ds.length := by omega
      simp [fam, h3]
    · rintro ⟨i, hi, rfl⟩
      have hi' := Finset.mem_range.1 hi
      have h3 : i < ds.dropLast.length := by simp [hd]; omega
      refine List.mem_iff_getElem.2 ⟨i, h3, ?_⟩
      have h4 : i < ds.length := by omega
      simp [fam, h4]
  rw [this]
  ext x
  simp

theorem prop57 (G : SimpleGraph (Fin n)) (S : VSet n) (hS : IsShredder G S) :
    ∃ cs, Reconstructible G S cs := by
  obtain ⟨ds, hnd, hfin, hpw, hlen⟩ := exists_sorted G S hS
  have hF := fam_ok G S ds hnd hfin
  obtain ⟨e, hd⟩ : ∃ e, ds.length = e + 3 := ⟨ds.length - 3, by omega⟩
  have hmono : ∀ i j, i ≤ j → j < e + 3 → (fam ds i).card ≤ (fam ds j).card :=
    fun i j hij hj => fam_mono ds hpw hij (by omega)
  rw [hd] at hF
  have hpos : ∀ k, k < e + 3 → 0 < (fam ds k).card := by
    intro k hk
    obtain ⟨x, hx⟩ := (hF.comp k hk).2.1.nonempty
    exact Finset.card_pos.2 ⟨x, hx⟩
  have hmem : ∀ D, D ∈ ds ↔ HypRecov.IsCompOf G S D := by
    intro D
    rw [← List.mem_toFinset, hfin, mem_components]
  rcases cuts_exist G S hS e (fam ds) hF hmono hpos with ⟨c, hc1, hc2, hc3⟩ | ⟨cs, hl, hc, hcs⟩
  · refine ⟨[c], hS, ?_, ds, hnd, hfin, hpw, Or.inl ⟨c, rfl, ?_⟩⟩
    · intro c' hc'
      rw [List.mem_singleton.1 hc']
      exact ⟨hc1, hc2⟩
    · rw [hc3, dropLast_eq ds e hd]
  · refine ⟨cs, hS, hc, ds, hnd, hfin, hpw, Or.inr ⟨by omega, ?_⟩⟩
    intro i
    have := hcs i.1 i.2
    rw [getElem!_eq, List.get_eq_getElem]
    exact this

end MaxIsoVertexCuts.Shredders.Dev.P57c

namespace MaxIsoVertexCuts.Shredders

theorem chk_proposition_5_7 {n : ℕ} (G : SimpleGraph (Fin n)) (S : VSet n)
    (hS : IsShredder G S) : ∃ cs, Reconstructible G S cs :=
  Dev.P57c.prop57 G S hS

end MaxIsoVertexCuts.Shredders
end
end

theorem solution : type_of% @MaxIsoVertexCuts.Shredders.chk_proposition_5_7 := @MaxIsoVertexCuts.Shredders.chk_proposition_5_7
