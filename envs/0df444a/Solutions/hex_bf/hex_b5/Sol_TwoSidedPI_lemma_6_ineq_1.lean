-- Prove2me | solution 1 for TwoSidedPI.lemma_6_ineq_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:21:13.678618+00:00
-- url     : https://prove2.me/submissions/b72e7192-66f1-49dd-ae76-8c80d57cc473

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB

open TwoSidedPI

namespace TwoSidedPI_Lemma6Ineq1

structure FinMatroid (B : Type*) [DecidableEq B] where
  indep : Finset B → Prop
  empty : indep ∅
  subset : ∀ {I J : Finset B}, I ⊆ J → indep J → indep I
  augment : ∀ {I J : Finset B}, indep I → indep J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ indep (insert e I)

noncomputable def sortDesc {B : Type*} (v : B → ℝ) (S : Finset B) : List B := by
  classical
  exact S.toList.mergeSort (fun x y => decide (v y ≤ v x))

lemma sortDesc_perm {B : Type*} (v : B → ℝ) (S : Finset B) :
    (sortDesc v S).Perm S.toList := by
  unfold sortDesc
  classical
  exact List.mergeSort_perm S.toList _

lemma sortDesc_nodup {B : Type*} (v : B → ℝ) (S : Finset B) :
    (sortDesc v S).Nodup :=
  (sortDesc_perm v S).nodup_iff.mpr S.nodup_toList

lemma sortDesc_length {B : Type*} (v : B → ℝ) (S : Finset B) :
    (sortDesc v S).length = S.card :=
  (sortDesc_perm v S).length_eq.trans S.length_toList

lemma mem_sortDesc {B : Type*} (v : B → ℝ) (S : Finset B) (x : B) :
    x ∈ sortDesc v S ↔ x ∈ S :=
  (sortDesc_perm v S).mem_iff.trans Finset.mem_toList

lemma sortDesc_pairwise {B : Type*} (v : B → ℝ) (S : Finset B) :
    (sortDesc v S).Pairwise (fun x y => v y ≤ v x) := by
  unfold sortDesc
  classical
  have h := List.pairwise_mergeSort
    (le := fun x y => decide (v y ≤ v x))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
    (fun a b => by
      rw [Bool.or_eq_true]
      rcases le_total (v b) (v a) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
    S.toList
  exact h.imp (fun hxy => by simpa only [decide_eq_true_eq] using hxy)

namespace FinMatroid

variable {B : Type*} [DecidableEq B]

def inCl (F : FinMatroid B) (I : Finset B) (e : B) : Prop :=
  e ∈ I ∨ ¬ F.indep (insert e I)

lemma inCl_mono {F : FinMatroid B} {I J : Finset B} (hIJ : I ⊆ J) {e : B}
    (he : F.inCl I e) : F.inCl J e := by
  rcases he with h | h
  · exact Or.inl (hIJ h)
  · right
    intro hJ
    exact h (F.subset (Finset.insert_subset_insert e hIJ) hJ)

lemma inCl_self {F : FinMatroid B} {I : Finset B} {e : B} (he : e ∈ I) : F.inCl I e :=
  Or.inl he

lemma indep_insert_of_not_inCl {F : FinMatroid B} {I : Finset B} {e : B}
    (he : ¬ F.inCl I e) : e ∉ I ∧ F.indep (insert e I) := by
  unfold inCl at he
  push Not at he
  exact he

lemma not_inCl_iff {F : FinMatroid B} {I : Finset B} {e : B} :
    ¬ F.inCl I e ↔ e ∉ I ∧ F.indep (insert e I) := by
  unfold inCl
  tauto

lemma inCl_exchange {F : FinMatroid B} {I : Finset B} {a b : B}
    (ha : ¬ F.inCl I a) (hb : ¬ F.inCl I b) (hba : F.inCl (insert a I) b) :
    ∀ x, F.inCl (insert a I) x ↔ F.inCl (insert b I) x := by
  obtain ⟨haI, hIa⟩ := indep_insert_of_not_inCl ha
  obtain ⟨hbI, hIb⟩ := indep_insert_of_not_inCl hb
  by_cases hab : a = b
  · subst hab; intro x; rfl
  have hnotab : ¬ F.indep (insert b (insert a I)) := by
    rcases hba with h | h
    · exfalso
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact hab rfl
      · exact hbI h'
    · exact h
  have hnotba : ¬ F.indep (insert a (insert b I)) := by
    rw [Finset.insert_comm]
    exact hnotab
  have aux : ∀ {u w : B}, u ∉ I → w ∉ I → F.indep (insert u I) → F.indep (insert w I) →
      ¬ F.indep (insert w (insert u I)) →
      ∀ x, F.inCl (insert u I) x → F.inCl (insert w I) x := by
    intro u w huI hwI hIu hIw hnot x hx
    by_contra hnx
    obtain ⟨hxw, hIwx⟩ := indep_insert_of_not_inCl hnx
    have hlt : (insert u I).card < (insert x (insert w I)).card := by
      rw [Finset.card_insert_of_notMem huI, Finset.card_insert_of_notMem hxw,
          Finset.card_insert_of_notMem hwI]
      omega
    obtain ⟨e, hemem, henot, heind⟩ := F.augment hIu hIwx hlt
    rcases Finset.mem_insert.mp hemem with rfl | he1
    · rcases hx with hx1 | hx2
      · exact henot hx1
      · exact hx2 heind
    · rcases Finset.mem_insert.mp he1 with rfl | he2
      · exact hnot heind
      · exact henot (Finset.mem_insert_of_mem he2)
  intro x
  exact ⟨aux haI hbI hIa hIb hnotab x, aux hbI haI hIb hIa hnotba x⟩

lemma inCl_insert_congr {F : FinMatroid B} {I J : Finset B} {e : B}
    (hI : F.indep I) (hJ : F.indep J) (hcard : I.card = J.card)
    (hcl : ∀ x, F.inCl I x ↔ F.inCl J x) (he : ¬ F.inCl I e) :
    ∀ x, F.inCl (insert e I) x ↔ F.inCl (insert e J) x := by
  have heJ : ¬ F.inCl J e := by rwa [← hcl e]
  obtain ⟨heI, hIe⟩ := indep_insert_of_not_inCl he
  obtain ⟨heJm, hJe⟩ := indep_insert_of_not_inCl heJ
  have aux : ∀ {A C : Finset B}, F.indep A → F.indep C → A.card = C.card →
      (∀ x, F.inCl A x ↔ F.inCl C x) → e ∉ A → e ∉ C →
      F.indep (insert e A) → F.indep (insert e C) →
      ∀ x, F.inCl (insert e A) x → F.inCl (insert e C) x := by
    intro A C hA hC hAC hclAC heA heC hAe hCe x hx
    by_contra hnx
    obtain ⟨hxCe, hCex⟩ := indep_insert_of_not_inCl hnx
    have hlt : (insert e A).card < (insert x (insert e C)).card := by
      rw [Finset.card_insert_of_notMem heA, Finset.card_insert_of_notMem hxCe,
          Finset.card_insert_of_notMem heC, hAC]
      omega
    obtain ⟨z, hzmem, hznot, hzind⟩ := F.augment hAe hCex hlt
    rcases Finset.mem_insert.mp hzmem with hzx | hz1
    · subst hzx
      rcases hx with hx1 | hx2
      · exact hznot hx1
      · exact hx2 hzind
    · rcases Finset.mem_insert.mp hz1 with hze | hz2
      · exact hznot (hze ▸ Finset.mem_insert_self e A)
      · have hzA : F.inCl A z := (hclAC z).mpr (Or.inl hz2)
        have hzAe : F.inCl (insert e A) z := inCl_mono (Finset.subset_insert e A) hzA
        rcases hzAe with h1 | h2
        · exact hznot h1
        · exact h2 hzind
  intro x
  exact ⟨aux hI hJ hcard hcl heI heJm hIe hJe x,
    aux hJ hI hcard.symm (fun y => (hcl y).symm) heJm heI hJe hIe x⟩

def contract (F : FinMatroid B) (X : Finset B) (hX : F.indep X) : FinMatroid B where
  indep I := Disjoint I X ∧ F.indep (I ∪ X)
  empty := ⟨Finset.disjoint_empty_left X, by simpa using hX⟩
  subset {I J} hIJ hJ :=
    ⟨Finset.disjoint_of_subset_left hIJ hJ.1,
     F.subset (Finset.union_subset_union_left hIJ) hJ.2⟩
  augment {I J} hI hJ hlt := by
    have hlt' : (I ∪ X).card < (J ∪ X).card := by
      rw [Finset.card_union_of_disjoint hI.1, Finset.card_union_of_disjoint hJ.1]
      omega
    obtain ⟨e, hemem, henot, heind⟩ := F.augment hI.2 hJ.2 hlt'
    have heX : e ∉ X := fun h => henot (Finset.mem_union_right I h)
    have heJ : e ∈ J := by
      rcases Finset.mem_union.mp hemem with h | h
      · exact h
      · exact absurd h heX
    have heI : e ∉ I := fun h => henot (Finset.mem_union_left X h)
    refine ⟨e, heJ, heI, ?_, ?_⟩
    · exact Finset.disjoint_insert_left.mpr ⟨heX, hI.1⟩
    · rw [Finset.insert_union]
      exact heind

def contractElem (F : FinMatroid B) (i : B) (hi : F.indep {i}) : FinMatroid B where
  indep I := i ∉ I ∧ F.indep (insert i I)
  empty := ⟨Finset.notMem_empty i, hi⟩
  subset {I J} hIJ hJ :=
    ⟨fun h => hJ.1 (hIJ h), F.subset (Finset.insert_subset_insert i hIJ) hJ.2⟩
  augment {I J} hI hJ hlt := by
    have hlt' : (insert i I).card < (insert i J).card := by
      rw [Finset.card_insert_of_notMem hI.1, Finset.card_insert_of_notMem hJ.1]
      omega
    obtain ⟨e, hemem, henot, heind⟩ := F.augment hI.2 hJ.2 hlt'
    have hei : e ≠ i := fun h => henot (h ▸ Finset.mem_insert_self i I)
    have heJ : e ∈ J := by
      rcases Finset.mem_insert.mp hemem with rfl | h
      · exact absurd rfl hei
      · exact h
    have heI : e ∉ I := fun h => henot (Finset.mem_insert_of_mem h)
    refine ⟨e, heJ, heI, ?_, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hei h1.symm
      · exact hI.1 h2
    · rw [Finset.insert_comm]
      exact heind

noncomputable def greedyAux (F : FinMatroid B) : List B → List B → List B
  | acc, [] => acc
  | acc, e :: es =>
    by
      classical
      exact greedyAux F (if F.inCl acc.toFinset e then acc else acc ++ [e]) es

noncomputable def greedy (F : FinMatroid B) (L : List B) : List B :=
  greedyAux F [] L

lemma greedyAux_props (F : FinMatroid B) (L : List B) :
    ∀ acc : List B, acc.Nodup → F.indep acc.toFinset →
      (greedyAux F acc L).Nodup ∧
      F.indep (greedyAux F acc L).toFinset ∧
      acc <+: greedyAux F acc L ∧
      (∀ e ∈ L, F.inCl (greedyAux F acc L).toFinset e) := by
  induction L with
  | nil =>
    intro acc hnd hind
    exact ⟨hnd, hind, List.prefix_refl acc, by simp⟩
  | cons a es ih =>
    intro acc hnd hind
    classical
    unfold greedyAux
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := ih acc hnd hind
      refine ⟨h1, h2, h3, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact inCl_mono (fun x hx => List.mem_toFinset.mpr (h3.subset (List.mem_toFinset.mp hx))) h
      · exact h4 e he'
    · obtain ⟨haacc, hinda⟩ := indep_insert_of_not_inCl h
      have ha_not : a ∉ acc := by simpa using haacc
      have hnd' : (acc ++ [a]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton a, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        exact fun hxy => ha_not (hy ▸ hxy ▸ hx)
      have hind' : F.indep (acc ++ [a]).toFinset := by
        have hset : (acc ++ [a]).toFinset = insert a acc.toFinset := by
          ext x; simp
        rw [hset]
        exact hinda
      obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [a]) hnd' hind'
      refine ⟨h1, h2, (List.prefix_append acc [a]).trans h3, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact inCl_self (List.mem_toFinset.mpr (h3.subset (by simp)))
      · exact h4 e he'

lemma greedyAux_sublist (F : FinMatroid B) (L : List B) :
    ∀ acc : List B, ∃ sub, List.Sublist sub L ∧ greedyAux F acc L = acc ++ sub := by
  induction L with
  | nil =>
    intro acc
    exact ⟨[], List.Sublist.slnil, by simp [greedyAux]⟩
  | cons a es ih =>
    intro acc
    classical
    unfold greedyAux
    split_ifs with h
    · obtain ⟨sub, hsub, heq⟩ := ih acc
      exact ⟨sub, List.Sublist.cons a hsub, heq⟩
    · obtain ⟨sub, hsub, heq⟩ := ih (acc ++ [a])
      refine ⟨a :: sub, List.Sublist.cons_cons a hsub, ?_⟩
      rw [heq, List.append_assoc]
      rfl

lemma greedyAux_inCl_before (F : FinMatroid B) (L : List B) (v : B → ℝ) :
    ∀ acc : List B, L.Pairwise (fun x y => v y ≤ v x) →
      ∀ (t : ℕ) (ht : t < (greedyAux F acc L).length), acc.length ≤ t →
      ∀ e ∈ L, v (greedyAux F acc L)[t] < v e →
        F.inCl ((greedyAux F acc L).take t).toFinset e := by
  induction L with
  | nil =>
    intro acc _ t _ _ e he
    simp at he
  | cons a es ih =>
    intro acc hpair t ht hlen e he hvlt
    rw [List.pairwise_cons] at hpair
    classical
    unfold greedyAux at ht hvlt ⊢
    split_ifs at ht hvlt ⊢ with ha
    · rcases List.mem_cons.mp he with rfl | he'
      · obtain ⟨sub, _, heq⟩ := greedyAux_sublist F es acc
        have hsub' : acc.toFinset ⊆ ((greedyAux F acc es).take t).toFinset := by
          intro x hx
          rw [List.mem_toFinset, heq, List.take_append, List.take_of_length_le hlen]
          exact List.mem_append_left _ (List.mem_toFinset.mp hx)
        exact inCl_mono hsub' ha
      · exact ih acc hpair.2 t ht hlen e he' hvlt
    · by_cases ht_eq : t = acc.length
      · subst ht_eq
        have hget : (greedyAux F (acc ++ [a]) es)[acc.length] = a := by
          obtain ⟨sub, _, heq⟩ := greedyAux_sublist F es (acc ++ [a])
          simp [heq]
        rw [hget] at hvlt
        rcases List.mem_cons.mp he with rfl | he'
        · exact absurd hvlt (lt_irrefl _)
        · exact absurd (hpair.1 e he') (not_le_of_gt hvlt)
      · have hlen' : (acc ++ [a]).length ≤ t := by simp; omega
        rcases List.mem_cons.mp he with hea | he'
        · subst hea
          obtain ⟨sub, _, heq⟩ := greedyAux_sublist F es (acc ++ [e])
          have hmem : e ∈ (greedyAux F (acc ++ [e]) es).take t := by
            rw [heq, List.take_append, List.take_of_length_le hlen']
            simp
          exact inCl_self (List.mem_toFinset.mpr hmem)
        · exact ih (acc ++ [a]) hpair.2 t ht hlen' e he' hvlt

lemma greedy_prefix_optimal (F : FinMatroid B) (L : List B) (v : B → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hmem : ∀ x, x ∈ L) (hpair : L.Pairwise (fun x y => v y ≤ v x))
    (k : ℕ) (J : Finset B) (hJ : F.indep J) (hJcard : J.card ≤ k) :
    ∑ x ∈ J, v x ≤ ∑ x ∈ ((greedy F L).take k).toFinset, v x := by
  set G := greedy F L
  obtain ⟨hGnd, hGind, _, hGcl⟩ := greedyAux_props F L [] List.nodup_nil F.empty
  have hGnd' : G.Nodup := hGnd
  have hGind' : F.indep G.toFinset := hGind
  have hGcl' : ∀ e ∈ L, F.inCl G.toFinset e := hGcl
  have hGk_nd : (G.take k).Nodup := hGnd'.take
  have hJleG : J.card ≤ (G.take k).length := by
    rw [List.length_take]
    refine le_min hJcard ?_
    by_contra hgt
    push Not at hgt
    have hlt : G.toFinset.card < J.card := by
      rwa [List.toFinset_card_of_nodup hGnd']
    obtain ⟨e, _, henot, heind⟩ := F.augment hGind' hJ hlt
    rcases hGcl' e (hmem e) with h1 | h2
    · exact henot h1
    · exact h2 heind
  let JL : List B := sortDesc v J
  have hJL_nd : JL.Nodup := sortDesc_nodup v J
  have hJL_len : JL.length = J.card := sortDesc_length v J
  have hJL_mem : ∀ x, x ∈ JL ↔ x ∈ J := mem_sortDesc v J
  have hJL_pair : JL.Pairwise (fun x y => v y ≤ v x) := sortDesc_pairwise v J
  have hJL_toFinset : JL.toFinset = J := by ext x; simp [hJL_mem]
  have hterm : ∀ (t : ℕ) (htJ : t < JL.length) (htG : t < (G.take k).length),
      v JL[t] ≤ v (G.take k)[t] := by
    intro t htJ htG
    by_contra hlt
    push Not at hlt
    have htG' : t < G.length := by rw [List.length_take] at htG; omega
    have hget : (G.take k)[t] = G[t] := List.getElem_take
    rw [hget] at hlt
    set A := (G.take t).toFinset
    set C := (JL.take (t + 1)).toFinset
    have hAind : F.indep A :=
      F.subset (fun x hx => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))) hGind'
    have hCind : F.indep C :=
      F.subset (fun x hx => (hJL_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))) hJ
    have hAcard : A.card = t := by
      rw [List.toFinset_card_of_nodup hGnd'.take, List.length_take, min_eq_left (le_of_lt htG')]
    have hCcard : C.card = t + 1 := by
      rw [List.toFinset_card_of_nodup hJL_nd.take, List.length_take, min_eq_left htJ]
    obtain ⟨e, heC, henotA, heind⟩ := F.augment hAind hCind (by omega)
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp heC)
    have hs_lt : s < t + 1 := by rw [List.length_take] at hs; omega
    have hs_len : s < JL.length := by rw [List.length_take] at hs; omega
    have hvs : v JL[t] ≤ v (JL.take (t + 1))[s] := by
      rw [List.getElem_take]
      by_cases hst : s = t
      · subst hst; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hJL_pair s t hs_len htJ (by omega)
    have hvlt' : v G[t] < v (JL.take (t + 1))[s] := lt_of_lt_of_le hlt hvs
    rcases greedyAux_inCl_before F L v [] hpair t htG' (Nat.zero_le t) _ (hmem _) hvlt' with h1 | h2
    · exact henotA h1
    · exact h2 heind
  rw [← hJL_toFinset, List.sum_toFinset _ hJL_nd, List.sum_toFinset _ hGk_nd]
  have hle_sum : ∀ (l1 l2 : List B), l1.length ≤ l2.length →
      (∀ (t : ℕ) (h1 : t < l1.length) (h2 : t < l2.length), v l1[t] ≤ v l2[t]) →
      (l1.map v).sum ≤ (l2.map v).sum := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _
      simp only [List.map_nil, List.sum_nil]
      exact List.sum_nonneg (fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, _, rfl⟩; exact hv x)
    | cons a as ih =>
      intro l2 hlen hpt
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.map_cons, List.sum_cons]
        have h0 : v a ≤ v b := hpt 0 (by simp) (by simp)
        have hrest := ih bs (by simp at hlen; omega) (fun t h1 h2 => hpt (t + 1) (by simpa) (by simpa))
        linarith
  exact hle_sum JL (G.take k) (by omega) hterm

lemma greedy_contractElem (F : FinMatroid B) (i : B) (hi : F.indep {i})
    (L : List B) (hiL : i ∈ L) :
    ∃ a b c, greedy F L = a ++ [b] ++ c ∧
      greedy (F.contractElem i hi) L = a ++ c ∧
      (∀ x, F.inCl (greedy F L).toFinset x ↔
        F.inCl (insert i (greedy (F.contractElem i hi) L).toFinset) x) := by
  let Fi := F.contractElem i hi
  have hstep : ∀ (rem accG accH : List B),
      accG.Nodup → accH.Nodup → F.indep accG.toFinset → Fi.indep accH.toFinset →
      ((accH = accG ∧ ¬ F.inCl accG.toFinset i) ∨
       (∃ a b c, accG = a ++ [b] ++ c ∧ accH = a ++ c ∧
         (∀ x, F.inCl accG.toFinset x ↔ F.inCl (insert i accH.toFinset) x))) →
      ((greedyAux Fi accH rem = greedyAux F accG rem ∧
          ¬ F.inCl (greedyAux F accG rem).toFinset i) ∨
       (∃ a b c, greedyAux F accG rem = a ++ [b] ++ c ∧
          greedyAux Fi accH rem = a ++ c ∧
          (∀ x, F.inCl (greedyAux F accG rem).toFinset x ↔
            F.inCl (insert i (greedyAux Fi accH rem).toFinset) x))) := by
    intro rem
    induction rem with
    | nil =>
      intro accG accH _ _ _ _ hinv
      simpa [greedyAux] using hinv
    | cons e es ih =>
      intro accG accH hndG hndH hindG hindH hinv
      classical
      have hFi_inCl : ∀ (H : Finset B), Fi.indep H → ∀ x, Fi.inCl H x ↔ F.inCl (insert i H) x := by
        intro H hH x
        unfold inCl
        show (x ∈ H ∨ ¬ (i ∉ insert x H ∧ F.indep (insert i (insert x H)))) ↔
          (x ∈ insert i H ∨ ¬ F.indep (insert x (insert i H)))
        rw [Finset.insert_comm i x, Finset.mem_insert]
        by_cases hxi : x = i
        · subst hxi; simp
        · simp [hxi, Ne.symm hxi, hH.1]
      unfold greedyAux
      rcases hinv with ⟨rfl, hni⟩ | ⟨a, b, c, hGeq, hHeq, hcl⟩
      · by_cases heG : F.inCl accH.toFinset e
        · have heFi : Fi.inCl accH.toFinset e :=
            (hFi_inCl accH.toFinset hindH e).mpr (inCl_mono (Finset.subset_insert i _) heG)
          simp only [heG, heFi, ↓reduceIte]
          exact ih accH accH hndG hndH hindG hindH (Or.inl ⟨rfl, hni⟩)
        · obtain ⟨heacc, hindeG⟩ := indep_insert_of_not_inCl heG
          have he_not : e ∉ accH := by simpa using heacc
          have hndG' : (accH ++ [e]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hndG, List.nodup_singleton e, ?_⟩
            intro x hx y hy; simp only [List.mem_singleton] at hy
            exact fun h => he_not (hy ▸ h ▸ hx)
          have hsetG' : (accH ++ [e]).toFinset = insert e accH.toFinset := by
            ext x; simp
          have hindG' : F.indep (accH ++ [e]).toFinset := by rw [hsetG']; exact hindeG
          by_cases hie : F.inCl (insert e accH.toFinset) i
          · have hcl' : ∀ x, F.inCl (insert e accH.toFinset) x ↔ F.inCl (insert i accH.toFinset) x :=
              inCl_exchange heG hni hie
            have heFi : Fi.inCl accH.toFinset e := by
              rw [hFi_inCl accH.toFinset hindH e, ← hcl' e]
              exact inCl_self (Finset.mem_insert_self e _)
            simp only [heG, heFi, ↓reduceIte]
            refine ih (accH ++ [e]) accH hndG' hndH hindG' hindH (Or.inr ?_)
            refine ⟨accH, e, [], by simp, by simp, ?_⟩
            rw [hsetG']
            exact hcl'
          · have hei : e ≠ i := by
              intro h; subst h; exact hie (inCl_self (Finset.mem_insert_self e _))
            obtain ⟨_, hindie⟩ := indep_insert_of_not_inCl hie
            have heFi : ¬ Fi.inCl accH.toFinset e := by
              rw [hFi_inCl accH.toFinset hindH e, not_inCl_iff]
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_insert]; push Not; exact ⟨hei, heacc⟩
              · rw [Finset.insert_comm]; exact hindie
            have hindH' : Fi.indep (accH ++ [e]).toFinset := by
              rw [hsetG']
              exact (indep_insert_of_not_inCl heFi).2
            simp only [heG, heFi, ↓reduceIte]
            refine ih (accH ++ [e]) (accH ++ [e]) hndG' hndG' hindG' hindH' (Or.inl ⟨rfl, ?_⟩)
            rw [hsetG']; exact hie
      · have he_iff : F.inCl accG.toFinset e ↔ Fi.inCl accH.toFinset e := by
          rw [hcl e, hFi_inCl accH.toFinset hindH e]
        by_cases heG : F.inCl accG.toFinset e
        · have heFi : Fi.inCl accH.toFinset e := he_iff.mp heG
          simp only [heG, heFi, ↓reduceIte]
          exact ih accG accH hndG hndH hindG hindH (Or.inr ⟨a, b, c, hGeq, hHeq, hcl⟩)
        · have heFi : ¬ Fi.inCl accH.toFinset e := fun h => heG (he_iff.mpr h)
          obtain ⟨heGnot, hindeG⟩ := indep_insert_of_not_inCl heG
          obtain ⟨heHnot, hindeH⟩ := indep_insert_of_not_inCl heFi
          have hsetG' : (accG ++ [e]).toFinset = insert e accG.toFinset := by ext x; simp
          have hsetH' : (accH ++ [e]).toFinset = insert e accH.toFinset := by ext x; simp
          have hndG' : (accG ++ [e]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hndG, List.nodup_singleton e, ?_⟩
            intro x hx y hy; simp only [List.mem_singleton] at hy
            exact fun h => heGnot (List.mem_toFinset.mpr (hy ▸ h ▸ hx))
          have hndH' : (accH ++ [e]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hndH, List.nodup_singleton e, ?_⟩
            intro x hx y hy; simp only [List.mem_singleton] at hy
            exact fun h => heHnot (List.mem_toFinset.mpr (hy ▸ h ▸ hx))
          have hcard : accG.toFinset.card = (insert i accH.toFinset).card := by
            rw [List.toFinset_card_of_nodup hndG, Finset.card_insert_of_notMem hindH.1,
                List.toFinset_card_of_nodup hndH, hGeq, hHeq]
            simp; omega
          have hcl' : ∀ x, F.inCl (insert e accG.toFinset) x ↔
              F.inCl (insert e (insert i accH.toFinset)) x :=
            inCl_insert_congr hindG hindH.2 hcard hcl heG
          simp only [heG, heFi, ↓reduceIte]
          refine ih (accG ++ [e]) (accH ++ [e]) hndG' hndH'
            (by rw [hsetG']; exact hindeG) (by rw [hsetH']; exact hindeH) (Or.inr ?_)
          refine ⟨a, b, c ++ [e], ?_, ?_, ?_⟩
          · rw [hGeq]; simp [List.append_assoc]
          · rw [hHeq]; simp [List.append_assoc]
          · intro x
            rw [hsetG', hsetH', hcl' x, Finset.insert_comm e i]
  have hinit : ([] = ([] : List B) ∧ ¬ F.inCl ([] : List B).toFinset i) :=
    ⟨rfl, by rw [not_inCl_iff]; exact ⟨by simp, by simpa using hi⟩⟩
  rcases hstep L [] [] List.nodup_nil List.nodup_nil F.empty Fi.empty (Or.inl hinit) with
    ⟨_, hni⟩ | h2
  · exfalso
    exact hni ((greedyAux_props F L [] List.nodup_nil F.empty).2.2.2 i hiL)
  · exact h2

lemma sum_take_diff_erase (v : B → ℝ) (a c : List B) (b : B)
    (k : ℕ) (hk : 1 ≤ k) :
    (((a ++ [b] ++ c).take k).map v).sum - (((a ++ c).take (k - 1)).map v).sum =
      v ((a ++ [b] ++ c)[min a.length (k - 1)]'(by
        have : min a.length (k - 1) ≤ a.length := min_le_left _ _
        simp)) := by
  by_cases hka : a.length ≤ k - 1
  · have hmin : min a.length (k - 1) = a.length := min_eq_left hka
    have hget : (a ++ [b] ++ c)[min a.length (k - 1)]'(by
        have : min a.length (k - 1) ≤ a.length := min_le_left _ _
        simp) = b := by
      simp [hmin, List.append_assoc]
    rw [hget]
    have h1 : (a ++ [b] ++ c).take k = a ++ [b] ++ c.take (k - 1 - a.length) := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          List.take_append, List.take_of_length_le (by simp; omega)]
      simp only [List.length_singleton, List.append_assoc]
      have hidx : k - a.length - 1 = k - 1 - a.length := by omega
      rw [hidx]
    have h2 : (a ++ c).take (k - 1) = a ++ c.take (k - 1 - a.length) := by
      rw [List.take_append, List.take_of_length_le hka]
    rw [h1, h2]
    simp [List.map_append, List.sum_append]
  · push Not at hka
    have hmin : min a.length (k - 1) = k - 1 := min_eq_right (le_of_lt hka)
    have hget : (a ++ [b] ++ c)[min a.length (k - 1)]'(by
        have : min a.length (k - 1) ≤ a.length := min_le_left _ _
        simp) = a[k - 1]'hka := by
      simp [hmin, List.append_assoc, List.getElem_append_left hka]
    rw [hget]
    have h1 : (a ++ [b] ++ c).take k = a.take k := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    have h2 : (a ++ c).take (k - 1) = a.take (k - 1) := by
      rw [List.take_append_of_le_length (by omega)]
    have htake : a.take k = a.take (k - 1) ++ [a[k - 1]'hka] := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      exact List.take_succ_eq_append_getElem hka
    rw [h1, h2, htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    ring

end FinMatroid

def ofMatroid {B : Type*} [DecidableEq B] (M : Matroid B) : FinMatroid B where
  indep I := M.Indep (I : Set B)
  empty := by simp [M.empty_indep]
  subset {I J} hIJ hJ := hJ.subset (Finset.coe_subset.mpr hIJ)
  augment {I J} hI hJ hlt := by
    have hlt' : (I : Set B).encard < (J : Set B).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    obtain ⟨e, hemem, heind⟩ := hI.exists_insert_of_encard_lt hJ hlt'
    refine ⟨e, Finset.mem_coe.mp hemem.1, fun h => hemem.2 (Finset.mem_coe.mpr h), ?_⟩
    simpa using heind

lemma optB_eq_greedy_take {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matroid B) (v : B → ℝ) (hv : ∀ k, 0 ≤ v k)
    (X : Finset B) (r : ℕ) (hX : M.Indep (X : Set B)) (hXr : X.card ≤ r)
    (L : List B) (hmem : ∀ x, x ∈ L) (hpair : L.Pairwise (fun x y => v y ≤ v x)) :
    let F := (ofMatroid M).contract X hX
    optB M v X r = (((F.greedy L).take (r - X.card)).map v).sum := by
  intro F
  unfold optB
  classical
  set S := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' X ∧ M.Indep ↑(B' ∪ X) ∧ (B' ∪ X).card ≤ r)
  have hS : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left X, ?_, ?_⟩⟩
    · simpa using hX
    · simpa using hXr
  rw [dif_pos hS]
  have hGprops := FinMatroid.greedyAux_props F L [] List.nodup_nil F.empty
  set G := F.greedy L
  have hGk_nd : (G.take (r - X.card)).Nodup := hGprops.1.take
  have hGk_ind : F.indep (G.take (r - X.card)).toFinset :=
    F.subset (fun x hx => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
      hGprops.2.1
  have hGk_card : (G.take (r - X.card)).toFinset.card ≤ r - X.card := by
    rw [List.toFinset_card_of_nodup hGk_nd]
    exact List.length_take_le _ _
  have hGk_mem : (G.take (r - X.card)).toFinset ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGk_ind.1, hGk_ind.2, ?_⟩
    rw [Finset.card_union_of_disjoint hGk_ind.1]
    omega
  apply le_antisymm
  · refine Finset.sup'_le hS _ (fun B' hB' => ?_)
    have hB'p := (Finset.mem_filter.mp hB').2
    have hB'ind : F.indep B' := ⟨hB'p.1, hB'p.2.1⟩
    have hB'card : B'.card ≤ r - X.card := by
      have := hB'p.2.2
      rw [Finset.card_union_of_disjoint hB'p.1] at this
      omega
    rw [← List.sum_toFinset _ hGk_nd]
    exact FinMatroid.greedy_prefix_optimal F L v hv hmem hpair (r - X.card) B' hB'ind hB'card
  · rw [← List.sum_toFinset _ hGk_nd]
    exact Finset.le_sup' (fun B' => ∑ i ∈ B', v i) hGk_mem

end TwoSidedPI_Lemma6Ineq1

open TwoSidedPI_Lemma6Ineq1

theorem solution {B : Type*} [Fintype B] [DecidableEq B] (M : Matroid B)
    (hE : M.E = Set.univ) (v : B → ℝ) (hv : ∀ k, 0 ≤ v k) (i : B) (X : Finset B) (r r' : ℕ)
    (hr : r' ≤ r) (hind : M.Indep ↑(insert i X)) (hcard : (insert i X).card ≤ r') :
    optB M v X r - optB M v (insert i X) r ≤ optB M v X r' - optB M v (insert i X) r' := by
  by_cases hiX : i ∈ X
  · rw [Finset.insert_eq_of_mem hiX]
    simp
  have hX : M.Indep (X : Set B) :=
    hind.subset (Finset.coe_subset.mpr (Finset.subset_insert i X))
  have hXcard' : X.card + 1 ≤ r' := by
    rwa [Finset.card_insert_of_notMem hiX] at hcard
  have hXcard : X.card + 1 ≤ r := le_trans hXcard' hr
  let L : List B := sortDesc v Finset.univ
  have hLmem : ∀ x : B, x ∈ L := fun x => (mem_sortDesc v Finset.univ x).mpr (Finset.mem_univ x)
  have hLpair : L.Pairwise (fun x y => v y ≤ v x) := sortDesc_pairwise v Finset.univ
  let F := (ofMatroid M).contract X hX
  have hiF : F.indep {i} := by
    refine ⟨Finset.disjoint_singleton_left.mpr hiX, ?_⟩
    simpa [ofMatroid, Finset.singleton_union] using hind
  have hF_eq : F.contractElem i hiF = (ofMatroid M).contract (insert i X) hind := by
    simp only [F, FinMatroid.contractElem, FinMatroid.contract, FinMatroid.mk.injEq]
    funext I
    apply propext
    constructor
    · rintro ⟨hiI, hdisj, hindI⟩
      refine ⟨Finset.disjoint_insert_right.mpr
        ⟨hiI, Finset.disjoint_of_subset_left (Finset.subset_insert i I) hdisj⟩, ?_⟩
      simpa [Finset.union_insert, Finset.insert_union] using hindI
    · rintro ⟨hdisj, hindI⟩
      have hiI : i ∉ I := (Finset.disjoint_insert_right.mp hdisj).1
      have hdisjX : Disjoint I X := (Finset.disjoint_insert_right.mp hdisj).2
      refine ⟨hiI, Finset.disjoint_insert_left.mpr ⟨hiX, hdisjX⟩, ?_⟩
      simpa [Finset.union_insert, Finset.insert_union] using hindI
  have hopt_r := optB_eq_greedy_take M v hv X r hX (by omega) L hLmem hLpair
  have hopt_r' := optB_eq_greedy_take M v hv X r' hX (by omega) L hLmem hLpair
  have hopt_ir := optB_eq_greedy_take M v hv (insert i X) r hind
    (by rw [Finset.card_insert_of_notMem hiX]; omega) L hLmem hLpair
  have hopt_ir' := optB_eq_greedy_take M v hv (insert i X) r' hind
    (by rw [Finset.card_insert_of_notMem hiX]; omega) L hLmem hLpair
  rw [hopt_r, hopt_r', hopt_ir, hopt_ir', ← hF_eq]
  rw [Finset.card_insert_of_notMem hiX]
  obtain ⟨a, b, c, hG, hH, _⟩ := F.greedy_contractElem i hiF L (hLmem i)
  have hGpair : (a ++ [b] ++ c).Pairwise (fun x y => v y ≤ v x) := by
    rw [← hG]
    obtain ⟨sub, hsub, heq⟩ := FinMatroid.greedyAux_sublist F L []
    rw [FinMatroid.greedy, heq, List.nil_append]
    exact hLpair.sublist hsub
  rw [hG, hH]
  have hr1 : r - (X.card + 1) = (r - X.card) - 1 := by omega
  have hr1' : r' - (X.card + 1) = (r' - X.card) - 1 := by omega
  rw [hr1, hr1']
  rw [FinMatroid.sum_take_diff_erase v a c b (r - X.card) (by omega)]
  rw [FinMatroid.sum_take_diff_erase v a c b (r' - X.card) (by omega)]
  have hlen1 : min a.length (r - X.card - 1) < (a ++ [b] ++ c).length := by
    have : min a.length (r - X.card - 1) ≤ a.length := min_le_left _ _
    simp
  have hlen2 : min a.length (r' - X.card - 1) < (a ++ [b] ++ c).length := by
    have : min a.length (r' - X.card - 1) ≤ a.length := min_le_left _ _
    simp
  have hle_idx : min a.length (r' - X.card - 1) ≤ min a.length (r - X.card - 1) :=
    min_le_min_left a.length (by omega)
  by_cases heq_idx : min a.length (r' - X.card - 1) = min a.length (r - X.card - 1)
  · simp [heq_idx]
  · exact List.pairwise_iff_getElem.mp hGpair _ _ hlen2 hlen1 (lt_of_le_of_ne hle_idx heq_idx)
