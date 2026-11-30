-- Prove2me | solution 1 for TwoMasterRoommates.Capped.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:53.010172+00:00
-- url     : https://prove2.me/submissions/9c244af6-5d8e-44d9-9809-bfd83dadac9e

import Mathlib
import Definitions.hex_d3.hex_ed.Def_TwoMasterRoommates_Capped_NormalForm
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open TwoMasterRoommates.Capped
def pIdx (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p - 1
theorem pIdx_pIdx (p : ℕ) : pIdx (pIdx p) = p := by
  unfold pIdx; split_ifs <;> omega
theorem pIdx_ne (p : ℕ) : pIdx p ≠ p := by
  unfold pIdx; split_ifs <;> omega
theorem pIdx_lt {p L : ℕ} (hp : p < L) (hL : L % 2 = 0) : pIdx p < L := by
  unfold pIdx; split_ifs <;> omega
def pairL {α : Type} [DecidableEq α] (L : List α) (v : α) : α := L.getD (pIdx (L.idxOf v)) v
theorem pairL_spec {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (hev : L.length % 2 = 0)
    (v : α) (hv : v ∈ L) :
    pairL L v ∈ L ∧ pairL L v ≠ v ∧ pairL L (pairL L v) = v := by
  have hp : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hv
  have hq : pIdx (L.idxOf v) < L.length := pIdx_lt hp hev
  have h1 : pairL L v = L[pIdx (L.idxOf v)] := by
    unfold pairL; rw [List.getD_eq_getElem _ _ hq]
  have hidx : L.idxOf (L[pIdx (L.idxOf v)]) = pIdx (L.idxOf v) := List.Nodup.idxOf_getElem hnd _ hq
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact List.getElem_mem hq
  · rw [h1]
    intro h
    have := congrArg L.idxOf h
    rw [hidx] at this
    exact pIdx_ne _ this
  · rw [h1]
    unfold pairL
    rw [hidx, pIdx_pIdx, List.getD_eq_getElem _ _ hp]
    exact List.getElem_idxOf hp
theorem pairL_even {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (k : ℕ)
    (hk : 2 * k + 1 < L.length) : pairL L L[2 * k] = L[2 * k + 1] := by
  unfold pairL
  rw [List.Nodup.idxOf_getElem hnd _ (by omega)]
  have : pIdx (2 * k) = 2 * k + 1 := by unfold pIdx; split_ifs <;> omega
  rw [this, List.getD_eq_getElem _ _ hk]
theorem even_card_of_invol {α : Type} [DecidableEq α] [LinearOrder α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    S.card % 2 = 0 := by
  have hsplit : S = S.filter (fun x => x < f x) ∪ S.filter (fun x => f x < x) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hne x hx) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hdisj : Disjoint (S.filter (fun x => x < f x)) (S.filter (fun x => f x < x)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
  have himg : (S.filter (fun x => x < f x)).image f = S.filter (fun x => f x < x) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨hmem x hx, by rw [hinv x hx]; exact hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨f y, ⟨hmem y hy, by rw [hinv y hy]; exact hlt⟩, hinv y hy⟩
  have hinj : Set.InjOn f (S.filter (fun x => x < f x) : Set α) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    rw [← hinv x hx.1, ← hinv y hy.1, hxy]
  have hc := Finset.card_union_of_disjoint hdisj
  rw [← hsplit, ← himg, Finset.card_image_of_injOn hinj] at hc
  omega
section
variable {R : Type} [LinearOrder R] {n : ℕ} (I : Instance R n) (M : Fin n → Fin n)
def own (cls : Bool) : Fin n → R := if cls then I.a else I.b
theorem r_eq_own (v x : Fin n) : I.r v x = own I (I.isA v) x := by
  unfold Instance.r own; cases I.isA v <;> simp
theorem mem_tierList (cls : Bool) (t : R) (v : Fin n) :
    v ∈ tierList I M cls t ↔
      (I.isA v = cls ∧ own I cls v = t ∧ I.isA (M v) = cls ∧ own I cls (M v) = t) := by
  unfold tierList own
  rw [List.mem_mergeSort]
  simp
theorem tierList_nodup (cls : Bool) (t : R) : (tierList I M cls t).Nodup := by
  unfold tierList
  exact (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange n).filter _)
theorem notKeep_iff (v : Fin n) :
    ¬ Keep I M v ↔ I.isA (M v) = I.isA v ∧ own I (I.isA v) (M v) = own I (I.isA v) v := by
  unfold Keep
  rw [r_eq_own, r_eq_own]
  constructor
  · intro h; push Not at h; exact ⟨h.1.symm, h.2.symm⟩
  · rintro ⟨h1, h2⟩; push Not; exact ⟨h1.symm, h2.symm⟩
theorem pred_eq (cls : Bool) (t : R) (v w w' : Fin n)
    (hw : I.isA w = I.isA v) (hw2 : own I (I.isA v) w = own I (I.isA v) v)
    (hw' : I.isA w' = I.isA v) (hw2' : own I (I.isA v) w' = own I (I.isA v) v) :
    (I.isA v = cls ∧ own I cls v = t ∧ I.isA w = cls ∧ own I cls w = t) ↔
      (I.isA v = cls ∧ own I cls v = t ∧ I.isA w' = cls ∧ own I cls w' = t) := by
  constructor
  · rintro ⟨rfl, h2, -, -⟩; exact ⟨rfl, h2, hw', by rw [hw2', h2]⟩
  · rintro ⟨rfl, h2, -, -⟩; exact ⟨rfl, h2, hw, by rw [hw2, h2]⟩
noncomputable def normM : Fin n → Fin n := fun v => by
  classical
  exact if Keep I M v then M v else
    pairL (tierList I M (I.isA v) (own I (I.isA v) v)) v
end
theorem lemma_B_2' {R : Type} [LinearOrder R] {n : ℕ}
    (I : Instance R n) (M : Fin n → Fin n) (hM : IsSolution I M) :
    ∃ M', IsSolution I M' ∧ Q I M' = Q I M ∧
      (∀ v, Keep I M v → M' v = M v) ∧ (∀ v, ¬ Keep I M v → ¬ Keep I M' v) ∧
      NormalForm I M' := by
  classical
  obtain ⟨⟨hinv, hfix⟩, hcap, hstab⟩ := hM
  set L : Bool → R → List (Fin n) := fun cls t => tierList I M cls t with hL
  have hev : ∀ cls t, (L cls t).length % 2 = 0 := by
    intro cls t
    have hc := even_card_of_invol (L cls t).toFinset M
      (by
        intro x hx
        rw [List.mem_toFinset, hL, mem_tierList] at hx ⊢
        exact ⟨hx.2.2.1, hx.2.2.2, by rw [hinv x]; exact hx.1, by rw [hinv x]; exact hx.2.1⟩)
      (fun x _ => hinv x) (fun x _ => hfix x)
    rwa [List.toFinset_card_of_nodup (tierList_nodup I M cls t)] at hc
  have hmemv : ∀ v, ¬ Keep I M v → v ∈ L (I.isA v) (own I (I.isA v) v) := by
    intro v hv
    rw [notKeep_iff] at hv
    rw [hL, mem_tierList]
    exact ⟨rfl, rfl, hv.1, hv.2⟩
  have hnM : ∀ v, ¬ Keep I M v → normM I M v = pairL (L (I.isA v) (own I (I.isA v) v)) v := by
    intro v hv; unfold normM; simp [hv, hL]
  have hkM : ∀ v, Keep I M v → normM I M v = M v := by
    intro v hv; unfold normM; simp [hv]
  have hpair : ∀ v, ¬ Keep I M v →
      let w := normM I M v
      w ∈ L (I.isA v) (own I (I.isA v) v) ∧ w ≠ v ∧
        pairL (L (I.isA v) (own I (I.isA v) v)) w = v := by
    intro v hv
    rw [hnM v hv]
    exact pairL_spec _ (tierList_nodup I M _ _) (hev _ _) v (hmemv v hv)
  have hwprops : ∀ v, ¬ Keep I M v →
      I.isA (normM I M v) = I.isA v ∧ own I (I.isA v) (normM I M v) = own I (I.isA v) v ∧
      ¬ Keep I M (normM I M v) := by
    intro v hv
    obtain ⟨hw, -, -⟩ := hpair v hv
    rw [hL, mem_tierList] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    refine ⟨h1, h2, ?_⟩
    rw [notKeep_iff, h1, h3, h4, h2]
    exact ⟨rfl, rfl⟩
  have hkeepM : ∀ v, Keep I M v → Keep I M (M v) := by
    intro v hv
    by_contra h
    rw [notKeep_iff, hinv] at h
    exact ((notKeep_iff I M v).2 ⟨h.1.symm, by rw [h.1]; exact h.2.symm⟩) hv
  have hinv' : Function.Involutive (normM I M) := by
    intro v
    by_cases hv : Keep I M v
    · rw [hkM v hv, hkM (M v) (hkeepM v hv), hinv]
    · obtain ⟨_, _, hback⟩ := hpair v hv
      obtain ⟨h1, h2, h3⟩ := hwprops v hv
      rw [hnM _ h3, h1, h2]
      exact hback
  have hfix' : ∀ v, normM I M v ≠ v := by
    intro v
    by_cases hv : Keep I M v
    · rw [hkM v hv]; exact hfix v
    · exact (hpair v hv).2.1
  have hQ : Q I (normM I M) = Q I M := by
    funext v
    unfold Q
    by_cases hv : Keep I M v
    · rw [hkM v hv]
    · rw [r_eq_own, r_eq_own, (hwprops v hv).2.1]
      rw [notKeep_iff] at hv
      exact hv.2.symm
  refine ⟨normM I M, ?_, hQ, hkM, ?_, ?_⟩
  · refine ⟨⟨hinv', hfix'⟩, ?_, ?_⟩
    · intro v; rw [hQ]; exact hcap v
    · intro u v hb
      apply hstab u v
      unfold Blocks at hb ⊢
      rw [hQ] at hb
      exact hb
  · intro v hv
    obtain ⟨h1, h2, -⟩ := hwprops v hv
    rw [notKeep_iff, h1, h2]
    rw [notKeep_iff] at hv
    exact ⟨rfl, rfl⟩
  · 
    have htl : ∀ cls t, tierList I (normM I M) cls t = tierList I M cls t := by
      intro cls t
      unfold tierList
      dsimp only
      congr 2
      funext v
      apply decide_eq_decide.2
      by_cases hv : Keep I M v
      · rw [hkM v hv]
      · obtain ⟨h1, h2, -⟩ := hwprops v hv
        rw [notKeep_iff] at hv
        exact pred_eq I cls t v _ _ h1 h2 hv.1 hv.2
    intro cls t
    rw [htl]
    refine ⟨Nat.even_iff.2 (hev cls t), ?_⟩
    intro k hk
    refine ⟨(L cls t)[2 * k], (L cls t)[2 * k + 1], ?_, ?_, ?_⟩
    · simp [hL, List.getElem?_eq_getElem (show 2 * k < (tierList I M cls t).length by omega)]
    · simp [hL, List.getElem?_eq_getElem hk]
    · have hmem : (L cls t)[2 * k] ∈ L cls t := List.getElem_mem _
      have hmem' : (L cls t)[2 * k] ∈ tierList I M cls t := hmem
      rw [mem_tierList] at hmem'
      obtain ⟨h1, h2, h3, h4⟩ := hmem'
      have hv : ¬ Keep I M (L cls t)[2 * k] := by
        rw [notKeep_iff, h1, h3, h4, h2]; exact ⟨rfl, rfl⟩
      rw [hnM _ hv]
      have := pairL_even (L cls t) (tierList_nodup I M cls t) k hk
      rw [h1, h2]
      exact this
end WSR
open TwoMasterRoommates.Capped
theorem solution {R : Type} [LinearOrder R] {n : ℕ}
    (I : Instance R n) (M : Fin n → Fin n) (hM : IsSolution I M) :
    ∃ M', IsSolution I M' ∧ Q I M' = Q I M ∧
      (∀ v, Keep I M v → M' v = M v) ∧ (∀ v, ¬ Keep I M v → ¬ Keep I M' v) ∧
      NormalForm I M' := WSR.lemma_B_2' I M hM
