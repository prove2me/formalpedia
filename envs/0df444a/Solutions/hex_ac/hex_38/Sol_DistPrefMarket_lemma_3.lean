-- Prove2me | solution 1 for DistPrefMarket.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:59:25.339728+00:00
-- url     : https://prove2.me/submissions/2415dd35-1011-4ca6-9448-7d5c7414a3ad

import Mathlib
import Definitions.hex_35.hex_76.Def_DistPrefMarket_FiniteMatroid

namespace P1DPM3
open DistPrefMarket

variable {E : Type*} [Fintype E] [DecidableEq E]

open Classical in
noncomputable def step (M : FiniteMatroid E) (I : Finset E) (e : E) : Finset E :=
  if M.Indep (insert e I) then insert e I else I

noncomputable def gf (M : FiniteMatroid E) (l : List E) : Finset E := l.foldl (step M) ∅

lemma greedy_eq (M : FiniteMatroid E) (π : LinearOrder E) :
    greedyBasis M π = gf M (priorityList π M.ground) := rfl

lemma rank_ge (M : FiniteMatroid E) {I X : Finset E} (hI : M.Indep I) (hIX : I ⊆ X) :
    I.card ≤ matroidRank M X := by
  classical
  unfold matroidRank
  convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIX, hI⟩)

lemma rank_attained (M : FiniteMatroid E) (X : Finset E) :
    ∃ J ⊆ X, M.Indep J ∧ J.card = matroidRank M X := by
  classical
  unfold matroidRank
  obtain ⟨J, hJ, he⟩ := Finset.exists_mem_eq_sup (X.powerset.filter M.Indep)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, M.empty_indep⟩⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ
  refine ⟨J, hJ.1, hJ.2, ?_⟩
  convert he.symm

lemma rank_mono (M : FiniteMatroid E) {X Y : Finset E} (h : X ⊆ Y) :
    matroidRank M X ≤ matroidRank M Y := by
  obtain ⟨J, hJX, hJ, hJc⟩ := rank_attained M X
  rw [← hJc]; exact rank_ge M hJ (hJX.trans h)

lemma rank_of_max (M : FiniteMatroid E) {I X : Finset E} (hI : M.Indep I) (hIX : I ⊆ X)
    (hmax : ∀ e ∈ X, e ∉ I → ¬ M.Indep (insert e I)) : I.card = matroidRank M X := by
  obtain ⟨J, hJX, hJ, hJc⟩ := rank_attained M X
  apply le_antisymm (rank_ge M hI hIX)
  by_contra h; push_neg at h
  obtain ⟨e, he, hins⟩ := M.augmentation hI hJ (by omega)
  rw [Finset.mem_sdiff] at he
  exact hmax e (hJX he.1) he.2 hins

lemma rank_insert_le (M : FiniteMatroid E) (X : Finset E) (x : E) :
    matroidRank M (insert x X) ≤ matroidRank M X + 1 := by
  obtain ⟨J, hJX, hJ, hJc⟩ := rank_attained M (insert x X)
  have h1 : J.erase x ⊆ X := by
    intro y hy
    rw [Finset.mem_erase] at hy
    have := hJX hy.2
    rw [Finset.mem_insert] at this
    tauto
  have h2 := rank_ge M (M.hereditary hJ (Finset.erase_subset x J)) h1
  have h3 := Finset.pred_card_le_card_erase (a := x) (s := J)
  omega

lemma gf_append (M : FiniteMatroid E) (l : List E) (z : E) :
    gf M (l ++ [z]) = step M (gf M l) z := by
  simp [gf, List.foldl_append]

lemma gf_inv (M : FiniteMatroid E) (l : List E) :
    M.Indep (gf M l) ∧ gf M l ⊆ l.toFinset ∧
      ∀ e ∈ l.toFinset, e ∉ gf M l → ¬ M.Indep (insert e (gf M l)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨M.empty_indep, by simp [gf], by simp⟩
  | append_singleton l z ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [gf_append]
    unfold step
    split_ifs with hz
    · refine ⟨hz, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton]
        rcases hy with rfl | hy
        · right; rfl
        · left; exact List.mem_toFinset.mp (h2 hy)
      · intro e he hne hind
        rw [Finset.mem_insert, not_or] at hne
        simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton] at he
        rcases he with he | he
        · apply h3 e (List.mem_toFinset.mpr he) hne.2
          apply M.hereditary hind
          intro y hy
          simp only [Finset.mem_insert] at hy ⊢
          tauto
        · exact hne.1 he
    · refine ⟨h1, ?_, ?_⟩
      · intro y hy
        have := h2 hy
        simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton] at this ⊢
        left; exact this
      · intro e he hne
        simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton] at he
        rcases he with he | rfl
        · exact h3 e (List.mem_toFinset.mpr he) hne
        · exact hz

lemma foldl_bounds (M : FiniteMatroid E) (q : List E) (I : Finset E) :
    I ⊆ q.foldl (step M) I ∧ q.foldl (step M) I ⊆ I ∪ q.toFinset := by
  induction q generalizing I with
  | nil => simp
  | cons z q ih =>
    simp only [List.foldl_cons]
    obtain ⟨a, b⟩ := ih (step M I z)
    have hs1 : I ⊆ step M I z := by
      unfold step; split_ifs
      · exact Finset.subset_insert _ _
      · exact le_rfl
    have hs2 : step M I z ⊆ insert z I := by
      unfold step; split_ifs
      · exact le_rfl
      · exact Finset.subset_insert _ _
    refine ⟨hs1.trans a, b.trans ?_⟩
    intro y hy
    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hy ⊢
    rcases hy with hy | hy
    · have := hs2 hy
      rw [Finset.mem_insert] at this
      tauto
    · tauto

/-- membership characterization -/
lemma mem_gf_iff (M : FiniteMatroid E) (p q : List E) (x : E) (hnd : (p ++ x :: q).Nodup) :
    (x ∈ gf M (p ++ x :: q) ↔
      matroidRank M (insert x p.toFinset) = matroidRank M p.toFinset + 1) ∧
    (x ∉ gf M (p ++ x :: q) →
      matroidRank M (insert x p.toFinset) = matroidRank M p.toFinset) := by
  have hxq : x ∉ q := by
    rw [List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1
  have hxp : x ∉ p := by
    rw [List.nodup_append] at hnd
    intro h; exact hnd.2.2 x h x (List.mem_cons_self) rfl
  have heq : p ++ x :: q = (p ++ [x]) ++ q := by simp
  have hb := foldl_bounds M q (gf M (p ++ [x]))
  have hiff : x ∈ gf M (p ++ x :: q) ↔ x ∈ gf M (p ++ [x]) := by
    rw [heq]
    unfold gf
    rw [List.foldl_append]
    constructor
    · intro h
      have := hb.2 h
      rw [Finset.mem_union, List.mem_toFinset] at this
      rcases this with h | h
      · exact h
      · exact absurd h hxq
    · intro h; exact hb.1 h
  obtain ⟨hI, hIp, hmax⟩ := gf_inv M p
  have hrank := rank_of_max M hI hIp hmax
  have hxI : x ∉ gf M p := fun h => hxp (List.mem_toFinset.mp (hIp h))
  have hstep : x ∈ gf M (p ++ [x]) ↔ M.Indep (insert x (gf M p)) := by
    rw [gf_append]; unfold step
    split_ifs with h
    · simp [h]
    · simp [h, hxI]
  rw [hiff, hstep]
  have hup := rank_insert_le M p.toFinset x
  have hind_imp : M.Indep (insert x (gf M p)) →
      matroidRank M (insert x p.toFinset) = matroidRank M p.toFinset + 1 := by
    intro h
    have := rank_ge M h (Finset.insert_subset_insert x hIp)
    rw [Finset.card_insert_of_notMem hxI] at this
    omega
  have hnind_imp : ¬ M.Indep (insert x (gf M p)) →
      matroidRank M (insert x p.toFinset) = matroidRank M p.toFinset := by
    intro h
    have := rank_of_max M hI (hIp.trans (Finset.subset_insert x _)) (by
      intro e he heI
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · exact h
      · exact hmax e he heI)
    omega
  refine ⟨⟨hind_imp, fun h => ?_⟩, hnind_imp⟩
  by_contra hn
  have := hnind_imp hn
  omega

lemma priorityList_nodup (π : LinearOrder E) (X : Finset E) : (priorityList π X).Nodup := by
  unfold priorityList; exact Finset.sort_nodup _ _

lemma mem_priorityList (π : LinearOrder E) (X : Finset E) (x : E) :
    x ∈ priorityList π X ↔ x ∈ X := by
  unfold priorityList; exact Finset.mem_sort _

lemma toFinset_priorityList (π : LinearOrder E) (X : Finset E) :
    (priorityList π X).toFinset = X := by
  ext x; rw [List.mem_toFinset, mem_priorityList]

/-- single-step inequality from greedy inclusion -/
lemma single_step (Mc Md : FiniteMatroid E) (hground : Mc.ground = Md.ground)
    (hg : ∀ π : LinearOrder E, greedyBasis Mc π ⊆ greedyBasis Md π)
    (A : Finset E) (x : E) (hA : A ⊆ Mc.ground) (hx : x ∈ Mc.ground) (hxA : x ∉ A) :
    matroidRank Mc (insert x A) + matroidRank Md A ≤ matroidRank Md (insert x A) + matroidRank Mc A := by
  classical
  set n := Fintype.card E
  let cls : E → ℕ := fun y => if y ∈ A then 0 else if y = x then 1 else 2
  let key : E → ℕ := fun y => cls y * n + (Fintype.equivFin E y).val
  have hlt : ∀ y, (Fintype.equivFin E y).val < n := fun y => (Fintype.equivFin E y).isLt
  have hinj : Function.Injective key := by
    intro a b h
    have ha := hlt a; have hb := hlt b
    have h1 : cls a = cls b := by
      simp only [key] at h
      have : cls a * n + _ = cls b * n + _ := h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hc | hc
      · have : (cls a + 1) * n ≤ cls b * n := Nat.mul_le_mul_right n hc
        nlinarith
      · have : (cls b + 1) * n ≤ cls a * n := Nat.mul_le_mul_right n hc
        nlinarith
    simp only [key, h1, Nat.add_left_cancel_iff] at h
    exact (Fintype.equivFin E).injective (Fin.ext h)
  let π : LinearOrder E := LinearOrder.lift' key hinj
  set l := priorityList π Mc.ground with hl
  have hl' : priorityList π Md.ground = l := by rw [hl, hground]
  have hpw : List.Pairwise (fun a b => key a ≤ key b) l := by
    rw [hl]; unfold priorityList
    letI := π
    exact Finset.pairwise_sort _ _
  have hnd : l.Nodup := priorityList_nodup π _
  have hxl : x ∈ l := (mem_priorityList π _ x).mpr hx
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hxl
  rw [hpq] at hpw hnd
  have hpA : p.toFinset = A := by
    ext y
    rw [List.mem_toFinset]
    rw [List.pairwise_append] at hpw
    constructor
    · intro hy
      have h1 := hpw.2.2 y hy x List.mem_cons_self
      have hne : y ≠ x := by
        intro h; subst h
        rw [List.nodup_append] at hnd
        exact hnd.2.2 y hy y List.mem_cons_self rfl
      by_contra hyA
      have : cls x = 1 := by simp [cls, hxA]
      have : cls y = 2 := by simp [cls, hyA, hne]
      have hx' := hlt x; have hy' := hlt y
      simp only [key] at h1
      rw [‹cls x = 1›, ‹cls y = 2›] at h1
      omega
    · intro hy
      have hyl : y ∈ l := (mem_priorityList π _ y).mpr (hA hy)
      rw [hpq] at hyl
      rcases List.mem_append.mp hyl with h | h
      · exact h
      · exfalso
        rcases List.mem_cons.mp h with h | h
        · exact hxA (h ▸ hy)
        · have := (List.pairwise_cons.mp hpw.2.1).1 y h
          have hcx : cls x = 1 := by simp [cls, hxA]
          have hcy : cls y = 0 := by simp [cls, hy]
          have hx' := hlt x; have hy' := hlt y
          simp only [key] at this
          rw [hcx, hcy] at this
          omega
  have hc := mem_gf_iff Mc p q x hnd
  have hd := mem_gf_iff Md p q x hnd
  rw [hpA] at hc hd
  have hgc := hg π
  rw [greedy_eq, greedy_eq, ← hl, hl', hpq] at hgc
  have hmono := rank_mono Md (Finset.subset_insert x A)
  by_cases hmem : x ∈ gf Mc (p ++ x :: q)
  · have e1 := hc.1.mp hmem
    have e2 := hd.1.mp (hgc hmem)
    omega
  · have e1 := hc.2 hmem
    omega

end P1DPM3

open DistPrefMarket P1DPM3 in
theorem solution {E : Type*} [Fintype E] [DecidableEq E] (Mc Md : FiniteMatroid E)
    (hground : Mc.ground = Md.ground) :
    IsMatroidQuotient Mc Md ↔
      ∀ π : LinearOrder E, greedyBasis Mc π ⊆ greedyBasis Md π := by
  constructor
  · rintro ⟨-, hq⟩ π x hx
    rw [greedy_eq] at hx ⊢
    rw [← hground]
    set l := priorityList π Mc.ground with hl
    have hnd : l.Nodup := priorityList_nodup π _
    have hxl : x ∈ l := by
      have := (gf_inv Mc l).2.1 hx
      exact List.mem_toFinset.mp this
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hxl
    rw [hpq] at hx hnd ⊢
    have hc := (mem_gf_iff Mc p q x hnd).1.mp hx
    have hd := mem_gf_iff Md p q x hnd
    have hsub : insert x p.toFinset ⊆ Mc.ground := by
      intro y hy
      rw [← toFinset_priorityList π Mc.ground, ← hl, hpq]
      simp only [Finset.mem_insert, List.mem_toFinset] at hy ⊢
      rcases hy with rfl | hy <;> simp [*]
    have := hq _ _ (Finset.subset_insert x _) hsub
    by_contra hn
    have := hd.2 hn
    omega
  · intro hg
    refine ⟨hground, ?_⟩
    intro A B hAB hB
    have hA : A ⊆ Mc.ground := hAB.trans hB
    have key : ∀ D : Finset E, D ⊆ Mc.ground →
        matroidRank Mc (A ∪ D) + matroidRank Md A ≤ matroidRank Md (A ∪ D) + matroidRank Mc A := by
      intro D
      induction D using Finset.induction_on with
      | empty => intro _; rw [Finset.union_empty]; omega
      | insert x D hxD ih =>
        intro hD
        have ih := ih ((Finset.subset_insert x D).trans hD)
        have hx : x ∈ Mc.ground := hD (Finset.mem_insert_self x D)
        rw [Finset.union_insert]
        by_cases hxAD : x ∈ A ∪ D
        · rw [Finset.insert_eq_of_mem hxAD]; exact ih
        · have := single_step Mc Md hground hg (A ∪ D) x
            (Finset.union_subset hA ((Finset.subset_insert x D).trans hD)) hx hxAD
          omega
    have := key B hB
    rw [Finset.union_eq_right.mpr hAB] at this
    have h1 := rank_mono Mc hAB
    have h2 := rank_mono Md hAB
    omega
