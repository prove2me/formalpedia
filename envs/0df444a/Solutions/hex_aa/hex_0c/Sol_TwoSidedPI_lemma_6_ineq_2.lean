-- Prove2me | solution 1 for TwoSidedPI.lemma_6_ineq_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:21:17.464547+00:00
-- url     : https://prove2.me/submissions/c93978a4-b98d-478e-af34-bbf61ecc6e6b

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB

open TwoSidedPI

namespace TwoSidedPI_Lemma6Ineq2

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

def truncate (F : FinMatroid B) (r : ℕ) : FinMatroid B where
  indep I := F.indep I ∧ I.card ≤ r
  empty := ⟨F.empty, by simp⟩
  subset {I J} hIJ hJ := ⟨F.subset hIJ hJ.1, le_trans (Finset.card_le_card hIJ) hJ.2⟩
  augment {I J} hI hJ hlt := by
    obtain ⟨e, heJ, heI, heind⟩ := F.augment hI.1 hJ.1 hlt
    refine ⟨e, heJ, heI, heind, ?_⟩
    rw [Finset.card_insert_of_notMem heI]
    omega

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

lemma contractElem_inCl_iff (F : FinMatroid B) (i : B) (hi : F.indep {i})
    (H : Finset B) (hH : (F.contractElem i hi).indep H) (x : B) :
    (F.contractElem i hi).inCl H x ↔ F.inCl (insert i H) x := by
  unfold inCl
  show (x ∈ H ∨ ¬ (i ∉ insert x H ∧ F.indep (insert i (insert x H)))) ↔
    (x ∈ insert i H ∨ ¬ F.indep (insert x (insert i H)))
  rw [Finset.insert_comm i x, Finset.mem_insert]
  by_cases hxi : x = i
  · subst hxi; simp
  · simp [hxi, Ne.symm hxi, hH.1]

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
        intro x hx y hy; simp only [List.mem_singleton] at hy
        exact fun hxy => ha_not (hy ▸ hxy ▸ hx)
      have hind' : F.indep (acc ++ [a]).toFinset := by
        have hset : (acc ++ [a]).toFinset = insert a acc.toFinset := by ext x; simp
        rw [hset]; exact hinda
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
      rw [heq, List.append_assoc]; rfl

lemma greedyAux_inCl_before (F : FinMatroid B) (L : List B) (v : B → ℝ) :
    ∀ acc : List B, L.Pairwise (fun x y => v y ≤ v x) →
      ∀ (t : ℕ) (ht : t < (greedyAux F acc L).length), acc.length ≤ t →
      ∀ e ∈ L, v (greedyAux F acc L)[t] < v e →
        F.inCl ((greedyAux F acc L).take t).toFinset e := by
  induction L with
  | nil =>
    intro acc _ t _ _ e he; simp at he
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
            rw [heq, List.take_append, List.take_of_length_le hlen']; simp
          exact inCl_self (List.mem_toFinset.mpr hmem)
        · exact ih (acc ++ [a]) hpair.2 t ht hlen' e he' hvlt

lemma greedy_optimal (F : FinMatroid B) (L : List B) (v : B → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hmem : ∀ x, x ∈ L) (hpair : L.Pairwise (fun x y => v y ≤ v x))
    (J : Finset B) (hJ : F.indep J) :
    ∑ x ∈ J, v x ≤ ∑ x ∈ (greedy F L).toFinset, v x := by
  set G := greedy F L
  obtain ⟨hGnd, hGind, _, hGcl⟩ := greedyAux_props F L [] List.nodup_nil F.empty
  have hGnd' : G.Nodup := hGnd
  have hGind' : F.indep G.toFinset := hGind
  have hGcl' : ∀ e ∈ L, F.inCl G.toFinset e := hGcl
  have hJleG : J.card ≤ G.length := by
    by_contra hgt
    push Not at hgt
    have hlt : G.toFinset.card < J.card := by rwa [List.toFinset_card_of_nodup hGnd']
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
  have hterm : ∀ (t : ℕ) (htJ : t < JL.length) (htG : t < G.length), v JL[t] ≤ v G[t] := by
    intro t htJ htG
    by_contra hlt
    push Not at hlt
    set A := (G.take t).toFinset
    set C := (JL.take (t + 1)).toFinset
    have hAind : F.indep A :=
      F.subset (fun x hx => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))) hGind'
    have hCind : F.indep C :=
      F.subset (fun x hx => (hJL_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))) hJ
    have hAcard : A.card = t := by
      rw [List.toFinset_card_of_nodup hGnd'.take, List.length_take, min_eq_left (le_of_lt htG)]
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
    rcases greedyAux_inCl_before F L v [] hpair t htG (Nat.zero_le t) _ (hmem _) hvlt' with h1 | h2
    · exact henotA h1
    · exact h2 heind
  rw [← hJL_toFinset, List.sum_toFinset _ hJL_nd, List.sum_toFinset _ hGnd']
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
  exact hle_sum JL G (by omega) hterm

lemma greedy_contractElem_strong (F : FinMatroid B) (i : B) (hi : F.indep {i})
    (L : List B) (hiL : i ∈ L) :
    ∃ a b c, greedy F L = a ++ [b] ++ c ∧
      greedy (F.contractElem i hi) L = a ++ c ∧
      ¬ F.inCl a.toFinset i ∧
      F.inCl (a ++ [b]).toFinset i ∧
      (∀ d : List B, d <+: c →
        ∀ x, F.inCl (a ++ [b] ++ d).toFinset x ↔ F.inCl (insert i (a ++ d).toFinset) x) := by
  let Fi := F.contractElem i hi
  have hstep : ∀ (rem accG accH : List B),
      accG.Nodup → accH.Nodup → F.indep accG.toFinset → Fi.indep accH.toFinset →
      ((accH = accG ∧ ¬ F.inCl accG.toFinset i) ∨
       (∃ a b c, accG = a ++ [b] ++ c ∧ accH = a ++ c ∧
         ¬ F.inCl a.toFinset i ∧
         F.inCl (a ++ [b]).toFinset i ∧
         (∀ d : List B, d <+: c →
           ∀ x, F.inCl (a ++ [b] ++ d).toFinset x ↔ F.inCl (insert i (a ++ d).toFinset) x))) →
      ((greedyAux Fi accH rem = greedyAux F accG rem ∧
          ¬ F.inCl (greedyAux F accG rem).toFinset i) ∨
       (∃ a b c, greedyAux F accG rem = a ++ [b] ++ c ∧
          greedyAux Fi accH rem = a ++ c ∧
          ¬ F.inCl a.toFinset i ∧
          F.inCl (a ++ [b]).toFinset i ∧
          (∀ d : List B, d <+: c →
            ∀ x, F.inCl (a ++ [b] ++ d).toFinset x ↔ F.inCl (insert i (a ++ d).toFinset) x))) := by
    intro rem
    induction rem with
    | nil =>
      intro accG accH _ _ _ _ hinv
      simpa [greedyAux] using hinv
    | cons e es ih =>
      intro accG accH hndG hndH hindG hindH hinv
      classical
      unfold greedyAux
      rcases hinv with ⟨rfl, hni⟩ | ⟨a, b, c, hGeq, hHeq, hna, hab, hpref⟩
      · by_cases heG : F.inCl accH.toFinset e
        · have heFi : Fi.inCl accH.toFinset e :=
            (F.contractElem_inCl_iff i hi accH.toFinset hindH e).mpr
              (inCl_mono (Finset.subset_insert i _) heG)
          simp only [heG, heFi, ↓reduceIte]
          exact ih accH accH hndG hndH hindG hindH (Or.inl ⟨rfl, hni⟩)
        · obtain ⟨heacc, hindeG⟩ := indep_insert_of_not_inCl heG
          have he_not : e ∉ accH := by simpa using heacc
          have hndG' : (accH ++ [e]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hndG, List.nodup_singleton e, ?_⟩
            intro x hx y hy; simp only [List.mem_singleton] at hy
            exact fun h => he_not (hy ▸ h ▸ hx)
          have hsetG' : (accH ++ [e]).toFinset = insert e accH.toFinset := by ext x; simp
          have hindG' : F.indep (accH ++ [e]).toFinset := by rw [hsetG']; exact hindeG
          by_cases hie : F.inCl (insert e accH.toFinset) i
          · have hcl' : ∀ x, F.inCl (insert e accH.toFinset) x ↔ F.inCl (insert i accH.toFinset) x :=
              inCl_exchange heG hni hie
            have heFi : Fi.inCl accH.toFinset e := by
              rw [F.contractElem_inCl_iff i hi accH.toFinset hindH e, ← hcl' e]
              exact inCl_self (Finset.mem_insert_self e _)
            simp only [heG, heFi, ↓reduceIte]
            refine ih (accH ++ [e]) accH hndG' hndH hindG' hindH (Or.inr ?_)
            refine ⟨accH, e, [], by simp, by simp, hni, by rwa [hsetG'], ?_⟩
            intro d hd x
            have hd_nil : d = [] := List.prefix_nil.mp hd
            subst hd_nil
            simp only [List.append_nil, hsetG']
            exact hcl' x
          · have hei : e ≠ i := by
              intro h; subst h; exact hie (inCl_self (Finset.mem_insert_self e _))
            obtain ⟨_, hindie⟩ := indep_insert_of_not_inCl hie
            have heFi : ¬ Fi.inCl accH.toFinset e := by
              rw [F.contractElem_inCl_iff i hi accH.toFinset hindH e, not_inCl_iff]
              refine ⟨?_, ?_⟩
              · rw [Finset.mem_insert]; push Not; exact ⟨hei, heacc⟩
              · rw [Finset.insert_comm]; exact hindie
            have hindH' : Fi.indep (accH ++ [e]).toFinset := by
              rw [hsetG']; exact (indep_insert_of_not_inCl heFi).2
            simp only [heG, heFi, ↓reduceIte]
            refine ih (accH ++ [e]) (accH ++ [e]) hndG' hndG' hindG' hindH' (Or.inl ⟨rfl, ?_⟩)
            rw [hsetG']; exact hie
      · have hcl : ∀ x, F.inCl accG.toFinset x ↔ F.inCl (insert i accH.toFinset) x := by
          rw [hGeq, hHeq]; exact hpref c (List.prefix_refl c)
        have he_iff : F.inCl accG.toFinset e ↔ Fi.inCl accH.toFinset e := by
          rw [hcl e, F.contractElem_inCl_iff i hi accH.toFinset hindH e]
        by_cases heG : F.inCl accG.toFinset e
        · have heFi : Fi.inCl accH.toFinset e := he_iff.mp heG
          simp only [heG, heFi, ↓reduceIte]
          exact ih accG accH hndG hndH hindG hindH (Or.inr ⟨a, b, c, hGeq, hHeq, hna, hab, hpref⟩)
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
          refine ⟨a, b, c ++ [e], ?_, ?_, hna, hab, ?_⟩
          · rw [hGeq]; simp [List.append_assoc]
          · rw [hHeq]; simp [List.append_assoc]
          · intro d hd x
            by_cases hdlen : d.length ≤ c.length
            · have hdc : d <+: c := by
                rcases hd with ⟨t, ht⟩
                have htake := congrArg (List.take c.length) ht
                rw [List.take_append_of_le_length (le_refl c.length), List.take_length] at htake
                have htake2 : (d ++ t).take c.length = d ++ t.take (c.length - d.length) := by
                  rw [List.take_append, List.take_of_length_le hdlen]
                rw [htake2] at htake
                exact ⟨t.take (c.length - d.length), htake⟩
              exact hpref d hdc x
            · have hdeq : d = c ++ [e] := by
                rcases hd with ⟨t, ht⟩
                have hlen := congrArg List.length ht
                simp at hlen
                have ht_nil : t = [] := by
                  cases t with
                  | nil => rfl
                  | cons _ _ => simp at hlen; omega
                subst ht_nil
                simpa using ht
              subst hdeq
              have h1 : a ++ [b] ++ (c ++ [e]) = accG ++ [e] := by
                rw [hGeq]; simp [List.append_assoc]
              have h2 : a ++ (c ++ [e]) = accH ++ [e] := by
                rw [hHeq]; simp [List.append_assoc]
              rw [h1, h2, hsetG', hsetH', hcl' x, Finset.insert_comm e i]
  have hinit : ([] = ([] : List B) ∧ ¬ F.inCl ([] : List B).toFinset i) :=
    ⟨rfl, by rw [not_inCl_iff]; exact ⟨by simp, by simpa using hi⟩⟩
  rcases hstep L [] [] List.nodup_nil List.nodup_nil F.empty Fi.empty (Or.inl hinit) with
    ⟨_, hni⟩ | h2
  · exfalso
    exact hni ((greedyAux_props F L [] List.nodup_nil F.empty).2.2.2 i hiL)
  · exact h2

lemma single_step_submod (F : FinMatroid B) (v : B → ℝ)
    (L : List B) (hmem : ∀ x, x ∈ L) (hpair : L.Pairwise (fun x y => v y ≤ v x))
    (i j : B) (hij : i ≠ j) (hij_ind : F.indep {i, j}) :
    let hi : F.indep {i} := F.subset (by simp) hij_ind
    let hj : F.indep {j} := F.subset (by simp) hij_ind
    let Fj := F.contractElem j hj
    let hi_j : Fj.indep {i} := ⟨by simp [hij.symm], by rwa [Finset.pair_comm]⟩
    ((F.greedy L).map v).sum - (((F.contractElem i hi).greedy L).map v).sum ≤
      ((Fj.greedy L).map v).sum - (((Fj.contractElem i hi_j).greedy L).map v).sum := by
  intro hi hj Fj hi_j
  obtain ⟨ai, bi, ci, hGi, hHi, _, habi, _⟩ := F.greedy_contractElem_strong i hi L (hmem i)
  obtain ⟨aj, bj, cj, hGj, hHj, _, _, hprefj⟩ := F.greedy_contractElem_strong j hj L (hmem j)
  obtain ⟨ai', bi', ci', hGi', hHi', hnai', _, _⟩ := Fj.greedy_contractElem_strong i hi_j L (hmem i)
  set G := F.greedy L
  set Hj := Fj.greedy L
  have hdiff1 : (G.map v).sum - (((F.contractElem i hi).greedy L).map v).sum = v bi := by
    rw [hGi, hHi]; simp [List.map_append, List.sum_append]
  have hdiff2 : (Hj.map v).sum - (((Fj.contractElem i hi_j).greedy L).map v).sum = v bi' := by
    rw [hGi', hHi']; simp [List.map_append, List.sum_append]
  rw [hdiff1, hdiff2]
  have hGpair : G.Pairwise (fun x y => v y ≤ v x) := by
    obtain ⟨sub, hsub, heq⟩ := greedyAux_sublist F L []
    show (greedyAux F [] L).Pairwise _
    rw [heq, List.nil_append]
    exact hpair.sublist hsub
  have hbi_eq : bi = G[ai.length]'(by rw [hGi]; simp) := by
    simp [hGi, List.append_assoc]
  have hbi'_eq : bi' = Hj[ai'.length]'(by rw [hGi']; simp) := by
    simp [hGi', List.append_assoc]
  have hHj_ind : Fj.indep Hj.toFinset := (greedyAux_props Fj L [] List.nodup_nil Fj.empty).2.1
  by_cases hcmp : ai.length < aj.length
  · have hpref_aij : ai ++ [bi] <+: aj := by
      have htake := congrArg (List.take (ai.length + 1)) (hGi.symm.trans hGj)
      have h1 : (ai ++ [bi] ++ ci).take (ai.length + 1) = ai ++ [bi] := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have h2 : (aj ++ [bj] ++ cj).take (ai.length + 1) = aj.take (ai.length + 1) := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      rw [h1, h2] at htake
      rw [htake]
      exact List.take_prefix _ _
    have hpref_Hj : ai ++ [bi] <+: Hj := by
      rw [hHj]; exact hpref_aij.trans (List.prefix_append aj cj)
    have hFj_cl : Fj.inCl (ai ++ [bi]).toFinset i := by
      have hind_ab : Fj.indep (ai ++ [bi]).toFinset :=
        Fj.subset (fun x hx => List.mem_toFinset.mpr (hpref_Hj.subset (List.mem_toFinset.mp hx))) hHj_ind
      rw [F.contractElem_inCl_iff j hj _ hind_ab i]
      exact inCl_mono (Finset.subset_insert j _) habi
    have hle : ai'.length ≤ ai.length := by
      by_contra hgt
      push Not at hgt
      have hsub_ai' : (ai ++ [bi]).toFinset ⊆ ai'.toFinset := by
        have htake1 : Hj.take (ai.length + 1) = ai ++ [bi] := by
          rcases hpref_Hj with ⟨t, ht⟩
          rw [← ht, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have htake2 : Hj.take ai'.length = ai' := by
          rw [hGi', List.append_assoc, List.take_append_of_le_length (le_refl _), List.take_length]
        have hpref2 : ai ++ [bi] <+: ai' := by
          rw [← htake1, ← htake2]
          have hmin : min (ai.length + 1) ai'.length = ai.length + 1 := min_eq_left hgt
          have : Hj.take (ai.length + 1) = (Hj.take ai'.length).take (ai.length + 1) := by
            rw [List.take_take, hmin]
          rw [this]
          exact List.take_prefix _ _
        exact fun x hx => List.mem_toFinset.mpr (hpref2.subset (List.mem_toFinset.mp hx))
      exact hnai' (inCl_mono hsub_ai' hFj_cl)
    have hlt_aj : ai'.length < aj.length := lt_of_le_of_lt hle hcmp
    have hget_eq : Hj[ai'.length]'(by rw [hGi']; simp) = G[ai'.length]'(by rw [hGj]; simp; omega) := by
      simp [hHj, hGj, List.append_assoc, List.getElem_append_left hlt_aj]
    rw [hbi_eq, hbi'_eq, hget_eq]
    by_cases heq : ai'.length = ai.length
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hGpair ai'.length ai.length
        (by rw [hGj]; simp; omega) (by rw [hGi]; simp) (lt_of_le_of_ne hle heq)
  · push Not at hcmp
    set k := ai.length - aj.length
    have hlenG : ai.length + 1 ≤ G.length := by rw [hGi]; simp
    have hlenG2 : G.length = aj.length + 1 + cj.length := by rw [hGj]; simp; omega
    have hk_le : k ≤ cj.length := by omega
    set d := cj.take k
    have hd_pref : d <+: cj := List.take_prefix k cj
    have hd_len : d.length = k := by rw [List.length_take, min_eq_left hk_le]
    have habd : ai ++ [bi] = aj ++ [bj] ++ d := by
      have htake := congrArg (List.take (ai.length + 1)) (hGi.symm.trans hGj)
      have h1 : (ai ++ [bi] ++ ci).take (ai.length + 1) = ai ++ [bi] := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have h2 : (aj ++ [bj] ++ cj).take (ai.length + 1) = aj ++ [bj] ++ d := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
        congr 1
        simp [d, k]
      rw [h1, h2] at htake
      exact htake
    have hpref_ajd : aj ++ d <+: Hj := by
      rw [hHj]
      rcases hd_pref with ⟨t, ht⟩
      exact ⟨t, by rw [← ht, List.append_assoc]⟩
    have hind_ajd : Fj.indep (aj ++ d).toFinset :=
      Fj.subset (fun x hx => List.mem_toFinset.mpr (hpref_ajd.subset (List.mem_toFinset.mp hx))) hHj_ind
    have hFj_cl : Fj.inCl (aj ++ d).toFinset i := by
      rw [F.contractElem_inCl_iff j hj _ hind_ajd i, ← hprefj d hd_pref i, ← habd]
      exact habi
    have hlt : ai'.length < ai.length := by
      by_contra hge
      push Not at hge
      have hlen_ajd : (aj ++ d).length = ai.length := by simp [hd_len, k]; omega
      have htake1 : Hj.take ai.length = aj ++ d := by
        rcases hpref_ajd with ⟨t, ht⟩
        rw [← ht, ← hlen_ajd, List.take_append_of_le_length (le_refl _), List.take_length]
      have htake2 : Hj.take ai'.length = ai' := by
        rw [hGi', List.append_assoc, List.take_append_of_le_length (le_refl _), List.take_length]
      have hpref2 : aj ++ d <+: ai' := by
        rw [← htake1, ← htake2]
        have hmin : min ai.length ai'.length = ai.length := min_eq_left hge
        have : Hj.take ai.length = (Hj.take ai'.length).take ai.length := by
          rw [List.take_take, hmin]
        rw [this]
        exact List.take_prefix _ _
      have hsub : (aj ++ d).toFinset ⊆ ai'.toFinset :=
        fun x hx => List.mem_toFinset.mpr (hpref2.subset (List.mem_toFinset.mp hx))
      exact hnai' (inCl_mono hsub hFj_cl)
    by_cases hlt_aj : ai'.length < aj.length
    · have hget_eq : Hj[ai'.length]'(by rw [hGi']; simp) = G[ai'.length]'(by rw [hGj]; simp; omega) := by
        simp [hHj, hGj, List.append_assoc, List.getElem_append_left hlt_aj]
      rw [hbi_eq, hbi'_eq, hget_eq]
      exact List.pairwise_iff_getElem.mp hGpair ai'.length ai.length
        (by rw [hGj]; simp; omega) (by rw [hGi]; simp) hlt
    · push Not at hlt_aj
      have hlt_G : ai'.length + 1 < G.length := by rw [hGi]; simp; omega
      have hlt_cj : ai'.length - aj.length < cj.length := by
        have h1 : ai'.length < Hj.length := by rw [hGi']; simp
        rw [hHj, List.length_append] at h1
        omega
      have hget_eq : Hj[ai'.length]'(by rw [hGi']; simp) = G[ai'.length + 1]'hlt_G := by
        have h1 : Hj[ai'.length]'(by rw [hGi']; simp) = cj[ai'.length - aj.length]'hlt_cj := by
          simp [hHj, List.getElem_append_right hlt_aj]
        have h2 : G[ai'.length + 1]'hlt_G = cj[ai'.length - aj.length]'hlt_cj := by
          have hle1 : (aj ++ [bj]).length ≤ ai'.length + 1 := by simp; omega
          have hsub : ai'.length + 1 - (aj ++ [bj]).length = ai'.length - aj.length := by simp
          simp only [hGj]
          rw [List.getElem_append_right hle1]
          congr 1
        rw [h1, h2]
      rw [hbi_eq, hbi'_eq, hget_eq]
      by_cases heq : ai'.length + 1 = ai.length
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hGpair (ai'.length + 1) ai.length
          hlt_G (by rw [hGi]; simp) (by omega)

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

lemma optB_eq_greedy_trunc {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matroid B) (v : B → ℝ) (hv : ∀ k, 0 ≤ v k)
    (Y : Finset B) (r' : ℕ) (hY : M.Indep (Y : Set B)) (hYr : Y.card ≤ r')
    (L : List B) (hmem : ∀ x, x ∈ L) (hpair : L.Pairwise (fun x y => v y ≤ v x)) :
    let F := ((ofMatroid M).truncate r').contract Y ⟨hY, hYr⟩
    optB M v Y r' = ((F.greedy L).map v).sum := by
  intro F
  unfold optB
  classical
  set S := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' Y ∧ M.Indep ↑(B' ∪ Y) ∧ (B' ∪ Y).card ≤ r')
  have hS : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left Y, ?_, ?_⟩⟩
    · simpa using hY
    · simpa using hYr
  rw [dif_pos hS]
  obtain ⟨hGnd, hGind, _, _⟩ := FinMatroid.greedyAux_props F L [] List.nodup_nil F.empty
  set G := F.greedy L
  have hGnd' : G.Nodup := hGnd
  have hGind' : F.indep G.toFinset := hGind
  have hGmem : G.toFinset ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGind'.1, hGind'.2.1, hGind'.2.2⟩
  apply le_antisymm
  · refine Finset.sup'_le hS _ (fun B' hB' => ?_)
    have hB'p := (Finset.mem_filter.mp hB').2
    have hB'ind : F.indep B' := ⟨hB'p.1, hB'p.2.1, hB'p.2.2⟩
    rw [← List.sum_toFinset _ hGnd']
    exact FinMatroid.greedy_optimal F L v hv hmem hpair B' hB'ind
  · rw [← List.sum_toFinset _ hGnd']
    exact Finset.le_sup' (fun B' => ∑ i ∈ B', v i) hGmem

lemma lemma_6_ineq_2_step {B : Type*} [Fintype B] [DecidableEq B] (M : Matroid B)
    (v : B → ℝ) (hv : ∀ k, 0 ≤ v k) (i j : B) (Y : Finset B) (r' : ℕ)
    (hij : i ≠ j) (hiY : i ∉ Y) (hjY : j ∉ Y)
    (hind : M.Indep ↑(insert i (insert j Y))) (hcard : (insert i (insert j Y)).card ≤ r') :
    optB M v Y r' - optB M v (insert i Y) r' ≤
      optB M v (insert j Y) r' - optB M v (insert i (insert j Y)) r' := by
  let L : List B := sortDesc v Finset.univ
  have hLmem : ∀ x : B, x ∈ L := fun x => (mem_sortDesc v Finset.univ x).mpr (Finset.mem_univ x)
  have hLpair : L.Pairwise (fun x y => v y ≤ v x) := sortDesc_pairwise v Finset.univ
  have hY : M.Indep (Y : Set B) :=
    hind.subset (Finset.coe_subset.mpr ((Finset.subset_insert j Y).trans (Finset.subset_insert i _)))
  have hiY_ind : M.Indep ↑(insert i Y) :=
    hind.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert i (Finset.subset_insert j Y)))
  have hjY_ind : M.Indep ↑(insert j Y) :=
    hind.subset (Finset.coe_subset.mpr (Finset.subset_insert i _))
  have hYcard : Y.card ≤ r' :=
    le_trans (Finset.card_le_card ((Finset.subset_insert j Y).trans (Finset.subset_insert i _))) hcard
  have hiYcard : (insert i Y).card ≤ r' :=
    le_trans (Finset.card_le_card (Finset.insert_subset_insert i (Finset.subset_insert j Y))) hcard
  have hjYcard : (insert j Y).card ≤ r' :=
    le_trans (Finset.card_le_card (Finset.subset_insert i _)) hcard
  let Mr := (ofMatroid M).truncate r'
  let FY := Mr.contract Y ⟨hY, hYcard⟩
  have hij_ind : FY.indep {i, j} := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiY
      · simp only [Finset.mem_singleton] at hx'; subst hx'; exact hjY
    · simpa [ofMatroid, Finset.insert_union, Finset.singleton_union] using hind
    · simpa [Finset.insert_union, Finset.singleton_union] using hcard
  have hiFY : FY.indep {i} := FY.subset (by simp) hij_ind
  have hjFY : FY.indep {j} := FY.subset (by simp) hij_ind
  let Fj := FY.contractElem j hjFY
  have hi_j : Fj.indep {i} := ⟨by simp [hij.symm], by rwa [Finset.pair_comm]⟩
  have hcontract_eq : ∀ (A : Finset B) (a : B) (hA : Mr.indep A) (haA : a ∉ A)
      (ha : (Mr.contract A hA).indep {a}) (haA_ind : Mr.indep (insert a A)),
      (Mr.contract A hA).contractElem a ha = Mr.contract (insert a A) haA_ind := by
    intro A a hA haA ha haA_ind
    simp only [FinMatroid.contractElem, FinMatroid.contract, FinMatroid.mk.injEq]
    funext I
    apply propext
    constructor
    · rintro ⟨haI, hdisj, hindI⟩
      refine ⟨Finset.disjoint_insert_right.mpr
        ⟨haI, Finset.disjoint_of_subset_left (Finset.subset_insert a I) hdisj⟩, ?_⟩
      simpa [Finset.union_insert, Finset.insert_union] using hindI
    · rintro ⟨hdisj, hindI⟩
      have haI : a ∉ I := (Finset.disjoint_insert_right.mp hdisj).1
      have hdisjA : Disjoint I A := (Finset.disjoint_insert_right.mp hdisj).2
      refine ⟨haI, Finset.disjoint_insert_left.mpr ⟨haA, hdisjA⟩, ?_⟩
      simpa [Finset.union_insert, Finset.insert_union] using hindI
  have h1 := optB_eq_greedy_trunc M v hv Y r' hY hYcard L hLmem hLpair
  have h2 := optB_eq_greedy_trunc M v hv (insert i Y) r' hiY_ind hiYcard L hLmem hLpair
  have h3 := optB_eq_greedy_trunc M v hv (insert j Y) r' hjY_ind hjYcard L hLmem hLpair
  have h4 := optB_eq_greedy_trunc M v hv (insert i (insert j Y)) r' hind hcard L hLmem hLpair
  have heq_i : FY.contractElem i hiFY = Mr.contract (insert i Y) ⟨hiY_ind, hiYcard⟩ :=
    hcontract_eq Y i ⟨hY, hYcard⟩ hiY hiFY ⟨hiY_ind, hiYcard⟩
  have heq_j : Fj = Mr.contract (insert j Y) ⟨hjY_ind, hjYcard⟩ :=
    hcontract_eq Y j ⟨hY, hYcard⟩ hjY hjFY ⟨hjY_ind, hjYcard⟩
  have hi_not_jY : i ∉ insert j Y := by
    rw [Finset.mem_insert]; push Not; exact ⟨hij, hiY⟩
  have heq_ij : Fj.contractElem i hi_j = Mr.contract (insert i (insert j Y)) ⟨hind, hcard⟩ := by
    have htmp : ∀ (F1 F2 : FinMatroid B) (hEq : F1 = F2) (h1 : F1.indep {i}) (h2 : F2.indep {i}),
        F1.contractElem i h1 = F2.contractElem i h2 := by
      rintro F1 _ rfl _ _; rfl
    have hi_j' : (Mr.contract (insert j Y) ⟨hjY_ind, hjYcard⟩).indep {i} := by
      rwa [← heq_j]
    rw [htmp Fj (Mr.contract (insert j Y) ⟨hjY_ind, hjYcard⟩) heq_j hi_j hi_j']
    exact hcontract_eq (insert j Y) i ⟨hjY_ind, hjYcard⟩ hi_not_jY hi_j' ⟨hind, hcard⟩
  rw [h1, h2, h3, h4]
  change ((FY.greedy L).map v).sum -
      (((Mr.contract (insert i Y) ⟨hiY_ind, hiYcard⟩).greedy L).map v).sum ≤
    (((Mr.contract (insert j Y) ⟨hjY_ind, hjYcard⟩).greedy L).map v).sum -
      (((Mr.contract (insert i (insert j Y)) ⟨hind, hcard⟩).greedy L).map v).sum
  rw [← heq_i, ← heq_j, ← heq_ij]
  exact FinMatroid.single_step_submod FY v L hLmem hLpair i j hij hij_ind

end TwoSidedPI_Lemma6Ineq2

open TwoSidedPI_Lemma6Ineq2

theorem solution {B : Type*} [Fintype B] [DecidableEq B] (M : Matroid B)
    (hE : M.E = Set.univ) (v : B → ℝ) (hv : ∀ k, 0 ≤ v k) (i : B) (X X' : Finset B) (r' : ℕ)
    (hXX' : X ⊆ X') (hi : i ∉ X') (hind : M.Indep ↑(insert i X'))
    (hcard : (insert i X').card ≤ r') :
    optB M v X r' - optB M v (insert i X) r' ≤ optB M v X' r' - optB M v (insert i X') r' := by
  have hmain : ∀ S : Finset B, Disjoint X S → i ∉ X ∪ S →
      M.Indep ↑(insert i (X ∪ S)) → (insert i (X ∪ S)).card ≤ r' →
      optB M v X r' - optB M v (insert i X) r' ≤
        optB M v (X ∪ S) r' - optB M v (insert i (X ∪ S)) r' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ _ _
      simp
    | @insert j S hjS ih =>
      intro hdisj hi_not hind_s hcard_s
      have hdisj_S : Disjoint X S :=
        Finset.disjoint_of_subset_right (Finset.subset_insert j S) hdisj
      have hjX : j ∉ X := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self j S)
      have hjXS : j ∉ X ∪ S := by
        rw [Finset.mem_union]; push Not; exact ⟨hjX, hjS⟩
      have hunion : X ∪ insert j S = insert j (X ∪ S) := by
        rw [Finset.union_insert]
      rw [hunion] at hi_not hind_s hcard_s ⊢
      have hij : i ≠ j := fun h => hi_not (h ▸ Finset.mem_insert_self j (X ∪ S))
      have hiXS : i ∉ X ∪ S := fun h => hi_not (Finset.mem_insert_of_mem h)
      have hind_sub : M.Indep ↑(insert i (X ∪ S)) :=
        hind_s.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert i (Finset.subset_insert j _)))
      have hcard_sub : (insert i (X ∪ S)).card ≤ r' :=
        le_trans (Finset.card_le_card (Finset.insert_subset_insert i (Finset.subset_insert j _))) hcard_s
      have h1 := ih hdisj_S hiXS hind_sub hcard_sub
      have h2 := lemma_6_ineq_2_step M v hv i j (X ∪ S) r' hij hiXS hjXS hind_s hcard_s
      exact le_trans h1 h2
  have hX'_eq : X ∪ (X' \ X) = X' := Finset.union_sdiff_of_subset hXX'
  have hdisj : Disjoint X (X' \ X) := Finset.disjoint_sdiff
  rw [← hX'_eq] at hi hind hcard ⊢
  exact hmain (X' \ X) hdisj hi hind hcard
