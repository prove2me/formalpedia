-- Prove2me | solution 1 for AgnosticTNS.Aux.APX.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:47:33.169664+00:00
-- url     : https://prove2.me/submissions/9c17398e-a9af-476e-ba20-76e97f39061d

import Mathlib
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
open Matrix

namespace AgnosticTNS.APXseq
section seq
variable {n : ℕ} (Ls : LearningSequence n)

def Anc : Fin Ls.L → Fin Ls.L → Prop := Relation.ReflTransGen (fun a b => b ∈ Ls.I a)

lemma anc_le {a b : Fin Ls.L} (h : Anc Ls a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans (le_of_lt (Ls.I_lt _ _ hbc)) ih

lemma F_disj_S (m j : Fin Ls.L) (hmj : m < j) : Disjoint (Ls.F j) (Ls.S m) := by
  refine (WellFoundedLT.induction (motive := fun m => ∀ j, m < j → Disjoint (Ls.F j) (Ls.S m)) m ?_) j hmj
  intro m ih j hmj
  rw [Ls.S_eq m, Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
  exact ⟨Ls.F_disjoint j m (ne_of_gt hmj),
    fun c hc => ih c (Ls.I_lt m c hc) j (lt_trans (Ls.I_lt m c hc) hmj)⟩

lemma mem_S_F (k : Fin Ls.L) (x : Fin n) (hx : x ∈ Ls.S k) : ∃ m, x ∈ Ls.F m ∧ Anc Ls k m := by
  refine (WellFoundedLT.induction (motive := fun k => ∀ x, x ∈ Ls.S k → ∃ m, x ∈ Ls.F m ∧ Anc Ls k m)
    k ?_) x hx
  intro k ih x hx
  rw [Ls.S_eq k, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with h | ⟨c, hc, hxc⟩
  · exact ⟨k, h, Relation.ReflTransGen.refl⟩
  · obtain ⟨m, hm, ha⟩ := ih c (Ls.I_lt k c hc) x hxc
    exact ⟨m, hm, Relation.ReflTransGen.head hc ha⟩

lemma parent_eq {c j p : Fin Ls.L} (hj : c ∈ Ls.I j) (hp : c ∈ Ls.I p) : j = p := by
  have hc : c.val ≠ Ls.L - 1 := by
    have := Ls.I_lt j c hj; have := j.2; omega
  exact (Ls.parent_unique c hc).unique hj hp

lemma anc_total {a b m : Fin Ls.L} (ha : Anc Ls a m) (hb : Anc Ls b m) :
    Anc Ls a b ∨ Anc Ls b a := by
  induction ha generalizing b with
  | refl => right; exact hb
  | @tail c m hac hcm ih =>
    rcases Relation.ReflTransGen.cases_tail hb with h | ⟨c', hbc', hc'm⟩
    · subst h; left; exact Relation.ReflTransGen.tail hac hcm
    · have := parent_eq Ls hcm hc'm
      subst this
      exact ih hbc'

lemma S_meet {c k : Fin Ls.L} {x : Fin n} (hc : x ∈ Ls.S c) (hk : x ∈ Ls.S k) :
    Anc Ls c k ∨ Anc Ls k c := by
  obtain ⟨m, hm, ham⟩ := mem_S_F Ls c x hc
  obtain ⟨m', hm', ham'⟩ := mem_S_F Ls k x hk
  have : m = m' := by
    by_contra hne
    exact Finset.disjoint_left.1 (Ls.F_disjoint m m' hne) hm hm'
  subst this
  exact anc_total Ls ham ham'

lemma anc_child {k c j : Fin Ls.L} (hk : Anc Ls k c) (hc : c ∈ Ls.I j) (hne : k ≠ c) :
    Anc Ls k j := by
  rcases Relation.ReflTransGen.cases_tail hk with h | ⟨p, hkp, hcp⟩
  · exact absurd h.symm hne
  · rw [parent_eq Ls hc hcp]; exact hkp

variable (R : Fin Ls.L → Finset (Fin n))

lemma M_sub_S (hR : ∀ i, R i ⊆ Mset Ls R i) (i : Fin Ls.L) : Mset Ls R i ⊆ Ls.S i := by
  refine WellFoundedLT.induction (motive := fun i => Mset Ls R i ⊆ Ls.S i) i ?_
  intro i ih
  unfold Mset; rw [Ls.S_eq i]
  exact Finset.union_subset_union le_rfl
    (Finset.biUnion_mono fun c hc => (hR c).trans (ih c (Ls.I_lt i c hc)))

lemma E_key (hR : ∀ i, R i ⊆ Mset Ls R i) (j k : Fin Ls.L) (hkj : k < j) :
    Mset Ls R j ∩ Ls.S k ⊆ R k := by
  refine (WellFoundedLT.induction (motive := fun j => ∀ k, k < j → Mset Ls R j ∩ Ls.S k ⊆ R k) j ?_) k hkj
  intro j ih k hkj x hx
  rw [Finset.mem_inter] at hx
  obtain ⟨hxM, hxS⟩ := hx
  unfold Mset at hxM
  rw [Finset.mem_union, Finset.mem_biUnion] at hxM
  rcases hxM with hF | ⟨c, hc, hxc⟩
  · exact absurd hxS (Finset.disjoint_left.1 (F_disj_S Ls k j hkj) hF)
  · rcases lt_trichotomy k c with hkc | hkc | hkc
    · exact ih c (Ls.I_lt j c hc) k hkc (Finset.mem_inter.2 ⟨hR c hxc, hxS⟩)
    · subst hkc; exact hxc
    · have hxSc : x ∈ Ls.S c := M_sub_S Ls R hR c (hR c hxc)
      rcases S_meet Ls hxSc hxS with h | h
      · exact absurd (anc_le Ls h) (not_le.2 hkc)
      · have := anc_le Ls (anc_child Ls h hc (ne_of_gt hkc))
        exact absurd this (not_le.2 hkj)

lemma Q_disj_M (hR : ∀ i, R i ⊆ Mset Ls R i) {k j : Fin Ls.L} (hkj : k < j) :
    Disjoint (Mset Ls R k \ R k) (Mset Ls R j) := by
  rw [Finset.disjoint_left]
  intro x hx hxj
  rw [Finset.mem_sdiff] at hx
  exact hx.2 (E_key Ls R hR j k hkj (Finset.mem_inter.2 ⟨hxj, M_sub_S Ls R hR k hx.1⟩))

lemma cover (hR : ∀ i, R i ⊆ Mset Ls R i) (p : Fin Ls.L → ℕ)
    (hval : ∀ i, (Mset Ls R i).card ≤ p i → R i = Mset Ls R i) (i : Fin Ls.L) (x : Fin n)
    (hx : x ∈ Ls.S i) (hxR : x ∉ R i) :
    ∃ k, p k < (Mset Ls R k).card ∧ x ∈ Mset Ls R k \ R k := by
  refine (WellFoundedLT.induction (motive := fun i => ∀ x, x ∈ Ls.S i → x ∉ R i →
    ∃ k, p k < (Mset Ls R k).card ∧ x ∈ Mset Ls R k \ R k) i ?_) x hx hxR
  intro i ih x hx hxR
  by_cases hxM : x ∈ Mset Ls R i
  · by_cases hc : p i < (Mset Ls R i).card
    · exact ⟨i, hc, Finset.mem_sdiff.2 ⟨hxM, hxR⟩⟩
    · exact absurd (hval i (not_lt.1 hc) ▸ hxM) hxR
  · rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hF | ⟨c, hc, hxc⟩
    · exact absurd (Finset.mem_union_left _ hF) hxM
    · have hxRc : x ∉ R c := fun h =>
        hxM (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, h⟩))
      exact ih c (Ls.I_lt i c hc) x hxc hxRc

lemma Q_disj_root (hR : ∀ i, R i ⊆ Mset Ls R i) (k : Fin Ls.L) :
    Disjoint (Mset Ls R k \ R k) (R Ls.root) := by
  by_cases hk : k = Ls.root
  · subst hk; exact Finset.sdiff_disjoint
  · have hlt : k < Ls.root := by
      have h1 := k.2
      have h2 : k.val ≠ Ls.L - 1 := fun h => hk (Fin.ext h)
      show k.val < Ls.L - 1; omega
    exact (Q_disj_M Ls R hR hlt).mono_right (hR _)

end seq
end AgnosticTNS.APXseq

open AgnosticTNS in
theorem solution {n d : ℕ} (χ : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (r : Fin n)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n) (σ : Fin Ls.L ≃ Fin n)
    (hF : ∀ i, Ls.F i = {σ i})
    (hS : ∀ i v, v ∈ Ls.S i ↔ ∀ w : T.Walk v r, σ i ∈ w.support)
    (hI : ∀ i j, j ∈ Ls.I i ↔ T.Adj (σ i) (σ j) ∧ ∀ w : T.Walk (σ j) r, σ i ∈ w.support)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card → σ i ∈ run.R i) :
    (∀ i, run.R i ⊆ Ls.S i ∧ (run.R i).card ≤ κ) ∧
    (∀ i x, x ∈ Ls.S i → x ∉ run.R i →
      ∃ k, k ≤ i ∧ κ < (Mset Ls run.R k).card ∧ x ∈ Mset Ls run.R k \ run.R k) ∧
    (∀ i j, i ≠ j → Disjoint (Mset Ls run.R i \ run.R i) (Mset Ls run.R j \ run.R j)) ∧
    (Finset.univ.filter fun i => κ < (Mset Ls run.R i).card).card ≤ n - 1 ∧
    (∀ i, (Mset Ls run.R i).card ≤ 1 + (Ls.I i).card * κ) := by
  classical
  have hR' : ∀ i, run.R i ⊆ Mset Ls run.R i := by
    intro i
    by_cases hc : κ < (Mset Ls run.R i).card
    · exact (hrun.2.1 i hc).1
    · exact le_of_eq (hrun.1 i (not_lt.1 hc))
  have hcardR : ∀ i, (run.R i).card ≤ κ := by
    intro i
    by_cases hc : κ < (Mset Ls run.R i).card
    · exact le_of_eq (hrun.2.1 i hc).2.1
    · rw [hrun.1 i (not_lt.1 hc)]; exact not_lt.1 hc
  refine ⟨fun i => ⟨(hR' i).trans (AgnosticTNS.APXseq.M_sub_S Ls run.R hR' i), hcardR i⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i x hx hxR
    refine (WellFoundedLT.induction (motive := fun i => ∀ x, x ∈ Ls.S i → x ∉ run.R i →
      ∃ k, k ≤ i ∧ κ < (Mset Ls run.R k).card ∧ x ∈ Mset Ls run.R k \ run.R k) i ?_) x hx hxR
    intro i ih x hx hxR
    by_cases hxM : x ∈ Mset Ls run.R i
    · by_cases hc : κ < (Mset Ls run.R i).card
      · exact ⟨i, le_rfl, hc, Finset.mem_sdiff.2 ⟨hxM, hxR⟩⟩
      · exact absurd (hrun.1 i (not_lt.1 hc) ▸ hxM) hxR
    · rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion] at hx
      rcases hx with hF' | ⟨c, hc, hxc⟩
      · exact absurd (Finset.mem_union_left _ hF') hxM
      · have hxRc : x ∉ run.R c := fun h =>
          hxM (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, h⟩))
        obtain ⟨k, hk, hk2⟩ := ih c (Ls.I_lt i c hc) x hxc hxRc
        exact ⟨k, hk.trans (le_of_lt (Ls.I_lt i c hc)), hk2⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (AgnosticTNS.APXseq.Q_disj_M Ls run.R hR' h).mono_right Finset.sdiff_subset
    · exact ((AgnosticTNS.APXseq.Q_disj_M Ls run.R hR' h).mono_right Finset.sdiff_subset).symm
  · set C := Finset.univ.filter fun i => κ < (Mset Ls run.R i).card with hC
    have hroot : σ Ls.root ∈ run.R Ls.root := by
      by_cases hc : κ < (Mset Ls run.R Ls.root).card
      · exact hR _ hc
      · rw [hrun.1 _ (not_lt.1 hc)]
        unfold Mset; rw [hF]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hne : ∀ k ∈ C, (Mset Ls run.R k \ run.R k).Nonempty := by
      intro k hk
      rw [hC, Finset.mem_filter] at hk
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have h1 := Finset.card_sdiff_add_card_eq_card (hR' k)
      have h3 : (run.R k).card = κ := (hrun.2.1 k hk.2).2.1
      have h4 : κ < (Mset Ls run.R k).card := hk.2
      rw [h, Finset.card_empty, zero_add, h3] at h1
      omega
    have hdisj : (C : Set (Fin Ls.L)).PairwiseDisjoint fun k => Mset Ls run.R k \ run.R k := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact (AgnosticTNS.APXseq.Q_disj_M Ls run.R hR' h).mono_right Finset.sdiff_subset
      · exact ((AgnosticTNS.APXseq.Q_disj_M Ls run.R hR' h).mono_right Finset.sdiff_subset).symm
    have hsub : C.biUnion (fun k => Mset Ls run.R k \ run.R k) ⊆
        Finset.univ \ {σ Ls.root} := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨k, -, hxk⟩ := hx
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro rfl
      exact Finset.disjoint_left.1 (AgnosticTNS.APXseq.Q_disj_root Ls run.R hR' k) hxk hroot
    have h1 : C.card ≤ (C.biUnion fun k => Mset Ls run.R k \ run.R k).card := by
      rw [Finset.card_biUnion hdisj]
      calc C.card = ∑ _k ∈ C, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun k hk => Finset.card_pos.2 (hne k hk)
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 (Finset.mem_univ _)),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h2
    omega
  · intro i
    unfold Mset
    rw [hF]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    have := Finset.card_biUnion_le (s := Ls.I i) (t := run.R)
    have h2 : ∑ j ∈ Ls.I i, (run.R j).card ≤ ∑ _j ∈ Ls.I i, κ := Finset.sum_le_sum fun j _ => hcardR j
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
