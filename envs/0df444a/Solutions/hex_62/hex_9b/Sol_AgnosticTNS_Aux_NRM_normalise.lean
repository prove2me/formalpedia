-- Prove2me | solution 1 for AgnosticTNS.Aux.NRM.normalise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:14.16042+00:00
-- url     : https://prove2.me/submissions/a8be09b8-3fd4-4239-973f-f6fb3e26ac28

import Mathlib
import Definitions.hex_01.hex_71.Def_AgnosticTNS_Supplement_IsNormalised
import Definitions.hex_6d.hex_05.Def_AgnosticTNS_Supplement_lcSeq
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr

namespace AgnosticTNS.Aux.NRMpf
open AgnosticTNS AgnosticTNS.Supplement

variable {n : ℕ}

/-- order-preserving embedding of `Fin (L-1)` into `Fin L` skipping `j` -/
def emb (Ls : LearningSequence n) (j : Fin Ls.L) (k : Fin (Ls.L - 1)) : Fin Ls.L :=
  if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

lemma emb_val (Ls : LearningSequence n) (j : Fin Ls.L) (k : Fin (Ls.L - 1)) :
    (emb Ls j k).val = if k.val < j.val then k.val else k.val + 1 := by
  unfold emb; split_ifs <;> rfl

lemma emb_ne (Ls : LearningSequence n) (j : Fin Ls.L) (k : Fin (Ls.L - 1)) : emb Ls j k ≠ j := by
  intro h; have := emb_val Ls j k; rw [h] at this; split_ifs at this <;> omega

lemma emb_inj (Ls : LearningSequence n) (j : Fin Ls.L) {a b : Fin (Ls.L - 1)}
    (h : emb Ls j a = emb Ls j b) : a = b := by
  have ha := emb_val Ls j a; have hb := emb_val Ls j b
  rw [h] at ha; apply Fin.ext; split_ifs at ha hb <;> omega

lemma emb_lt (Ls : LearningSequence n) (j : Fin Ls.L) {a b : Fin (Ls.L - 1)}
    (h : emb Ls j a < emb Ls j b) : a < b := by
  have ha := emb_val Ls j a; have hb := emb_val Ls j b
  rw [Fin.lt_def] at h ⊢; split_ifs at ha hb <;> omega

lemma exists_emb (Ls : LearningSequence n) (j k : Fin Ls.L) (hk : k ≠ j) :
    ∃ k', emb Ls j k' = k := by
  have hk' : k.val ≠ j.val := fun h => hk (Fin.ext h)
  have := k.isLt
  rcases Nat.lt_or_ge k.val j.val with h | h
  · refine ⟨⟨k.val, by omega⟩, Fin.ext ?_⟩
    rw [emb_val]; simp [h]
  · refine ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
    rw [emb_val]; simp only; split_ifs <;> omega

lemma not_root_of_mem (Ls : LearningSequence n) {k c : Fin Ls.L} (h : k ∈ Ls.I c) :
    k.val ≠ Ls.L - 1 := by
  intro hk
  apply Ls.root_no_parent c
  have : k = ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := Fin.ext hk
  rw [← this]; exact h

lemma filter_biUnion (Ls : LearningSequence n) (j : Fin Ls.L) (T : Finset (Fin Ls.L))
    (hT : j ∉ T) (f : Fin Ls.L → Finset (Fin n)) :
    (Finset.univ.filter fun k' => emb Ls j k' ∈ T).biUnion (fun k' => f (emb Ls j k')) =
      T.biUnion f := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k', hk', hx⟩; exact ⟨_, hk', hx⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨k', rfl⟩ := exists_emb Ls j t (fun h => hT (h ▸ ht))
    exact ⟨k', ht, hx⟩

lemma filter_image (Ls : LearningSequence n) (j : Fin Ls.L) (T : Finset (Fin Ls.L))
    (hT : j ∉ T) (f : Fin Ls.L → Finset (Fin n)) :
    (Finset.univ.filter fun k' => emb Ls j k' ∈ T).image (fun k' => f (emb Ls j k')) =
      T.image f := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k', hk', hx⟩; exact ⟨_, hk', hx⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨k', rfl⟩ := exists_emb Ls j t (fun h => hT (h ▸ ht))
    exact ⟨k', ht, hx⟩

section remove
variable (Ls : LearningSequence n) (i j : Fin Ls.L) (hF : Ls.F i = ∅) (hI : Ls.I i = {j})

include hI in
lemma j_lt : j < i := Ls.I_lt i j (by rw [hI]; exact Finset.mem_singleton_self j)

/-- modified children: step `i` inherits the children of `j` -/
def Ip (k : Fin Ls.L) : Finset (Fin Ls.L) := if k = i then Ls.I j else Ls.I k
/-- modified fresh sets: step `i` inherits the fresh set of `j` -/
def Fp (k : Fin Ls.L) : Finset (Fin n) := if k = i then Ls.F j else Ls.F k

include hI in
lemma j_notin (k : Fin Ls.L) : j ∉ Ip Ls i j k := by
  unfold Ip
  split_ifs with hk
  · intro h; exact absurd (Ls.I_lt j j h) (lt_irrefl _)
  · intro h
    have hji : j ∈ Ls.I i := by rw [hI]; exact Finset.mem_singleton_self j
    exact hk ((Ls.parent_unique j (not_root_of_mem Ls hji)).unique h hji)

include hF hI in
lemma S_i : Ls.S i = Ls.S j := by
  rw [Ls.S_eq i, hF, hI]; simp

include hF hI in
lemma S_eq' (k : Fin Ls.L) : Ls.S k = Fp Ls i j k ∪ (Ip Ls i j k).biUnion Ls.S := by
  unfold Fp Ip
  split_ifs with hk
  · rw [hk, S_i Ls i j hF hI]; exact Ls.S_eq j
  · exact Ls.S_eq k

include hI in
lemma Ip_lt (k c : Fin Ls.L) (hc : c ∈ Ip Ls i j k) : c < k := by
  unfold Ip at hc
  split_ifs at hc with hk
  · rw [hk]; exact (Ls.I_lt j c hc).trans (j_lt Ls i j hI)
  · exact Ls.I_lt k c hc

lemma root_lt (hji : j < i) : j.val < Ls.L - 1 := by
  have := i.isLt; rw [Fin.lt_def] at hji; omega

lemma L_ge (hji : j < i) : 2 ≤ Ls.L := by
  have := i.isLt; rw [Fin.lt_def] at hji; omega

/-- Removing the repeat step: step `j` is deleted and `i` takes over its fresh set and children. -/
def remove : LearningSequence n where
  L := Ls.L - 1
  L_pos := by have := L_ge Ls i j (j_lt Ls i j hI); omega
  S k := Ls.S (emb Ls j k)
  I k := Finset.univ.filter fun k' => emb Ls j k' ∈ Ip Ls i j (emb Ls j k)
  F k := Fp Ls i j (emb Ls j k)
  S_nonempty k := Ls.S_nonempty _
  I_lt k k' hk' := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    exact emb_lt Ls j (Ip_lt Ls i j hI _ _ hk')
  S_eq k := by
    rw [filter_biUnion Ls j _ (j_notin Ls i j hI _) Ls.S]
    exact S_eq' Ls i j hF hI _
  F_disjoint_S k k' hk' := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    unfold Fp; unfold Ip at hk'
    split_ifs at hk' ⊢ with h
    · exact Ls.F_disjoint_S j _ hk'
    · exact Ls.F_disjoint_S _ _ hk'
  S_disjoint k a ha b hb hab := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hne : emb Ls j a ≠ emb Ls j b := fun h => hab (emb_inj Ls j h)
    unfold Ip at ha hb
    split_ifs at ha hb with h
    · exact Ls.S_disjoint j _ ha _ hb hne
    · exact Ls.S_disjoint _ _ ha _ hb hne
  F_disjoint a b hab := by
    have hne : emb Ls j a ≠ emb Ls j b := fun h => hab (emb_inj Ls j h)
    have ha := emb_ne Ls j a
    have hb := emb_ne Ls j b
    unfold Fp
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Ls.F_disjoint j _ (Ne.symm hb)
    · exact Ls.F_disjoint _ j ha
    · exact Ls.F_disjoint _ _ hne
  parent_unique k hk := by
    have hji := j_lt Ls i j hI
    have hrt := root_lt Ls i j hji
    have hek : (emb Ls j k).val ≠ Ls.L - 1 := by
      rw [emb_val]; have := k.isLt; split_ifs <;> omega
    obtain ⟨p, hp, hpu⟩ := Ls.parent_unique (emb Ls j k) hek
    have hpi : p ≠ i := by
      rintro rfl; rw [hI, Finset.mem_singleton] at hp; exact emb_ne Ls j k hp
    set q : Fin Ls.L := if p = j then i else p with hq
    have hqj : q ≠ j := by
      rw [hq]; split_ifs with h
      · exact fun h' => absurd h' (ne_of_gt hji)
      · exact h
    obtain ⟨q₁, hq₁⟩ := exists_emb Ls j q hqj
    have hqv1 : p = j → q = i := fun h1 => by rw [hq, if_pos h1]
    have hqv2 : p ≠ j → q = p := fun h1 => by rw [hq, if_neg h1]
    have hmem : ∀ c, c ≠ j → (emb Ls j k ∈ Ip Ls i j c ↔ c = q) := by
      intro c hcj
      unfold Ip
      constructor
      · intro hc
        split_ifs at hc with hci
        · rw [hci, hqv1 (hpu j hc).symm]
        · have hcp := hpu c hc
          rw [hqv2 (hcp ▸ hcj), hcp]
      · rintro rfl
        by_cases h1 : p = j
        · rw [if_pos (hqv1 h1)]; rw [h1] at hp; exact hp
        · rw [hqv2 h1, if_neg hpi]; exact hp
    refine ⟨q₁, ?_, ?_⟩
    · show k ∈ Finset.univ.filter _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hq₁, hmem q hqj]
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [hmem _ (emb_ne Ls j c), ← hq₁] at hc
      exact emb_inj Ls j hc
  root_no_parent k := by
    have hji := j_lt Ls i j hI
    have hrt := root_lt Ls i j hji
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have he : emb Ls j ⟨Ls.L - 1 - 1, by have := L_ge Ls i j hji; omega⟩ =
        ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := by
      apply Fin.ext; rw [emb_val]; simp only [Fin.val_mk]; split_ifs <;> omega
    rw [he]
    unfold Ip
    split_ifs
    · exact Ls.root_no_parent j
    · exact Ls.root_no_parent _
  S_root := by
    have hji := j_lt Ls i j hI
    have hrt := root_lt Ls i j hji
    have he : emb Ls j ⟨Ls.L - 1 - 1, by have := L_ge Ls i j hji; omega⟩ =
        ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := by
      apply Fin.ext; rw [emb_val]; simp only [Fin.val_mk]; split_ifs <;> omega
    show Ls.S (emb Ls j _) = _
    rw [he]; exact Ls.S_root

lemma remove_corr (k₁ : Fin (remove Ls i j hF hI).L) :
    ∃ b : Fin Ls.L, (remove Ls i j hF hI).S k₁ = Ls.S b ∧ (remove Ls i j hF hI).F k₁ = Ls.F b ∧
      ((remove Ls i j hF hI).I k₁).image (remove Ls i j hF hI).S = (Ls.I b).image Ls.S := by
  have himg : ((remove Ls i j hF hI).I k₁).image (remove Ls i j hF hI).S =
      (Ip Ls i j (emb Ls j k₁)).image Ls.S :=
    filter_image Ls j _ (j_notin Ls i j hI _) Ls.S
  rw [himg]
  by_cases hk : emb Ls j k₁ = i
  · refine ⟨j, ?_, ?_, ?_⟩
    · show Ls.S (emb Ls j k₁) = _
      rw [hk, S_i Ls i j hF hI]
    · show Fp Ls i j (emb Ls j k₁) = _
      unfold Fp; rw [if_pos hk]
    · unfold Ip; rw [if_pos hk]
  · refine ⟨emb Ls j k₁, rfl, ?_, ?_⟩
    · show Fp Ls i j (emb Ls j k₁) = _
      unfold Fp; rw [if_neg hk]
    · unfold Ip; rw [if_neg hk]

end remove

def Corr (A B : LearningSequence n) : Prop :=
  ∀ a, ∃ b, A.S a = B.S b ∧ A.F a = B.F b ∧ (A.I a).image A.S = (B.I b).image B.S

lemma corr_trans {A B C : LearningSequence n} (h1 : Corr A B) (h2 : Corr B C) : Corr A C := by
  intro a
  obtain ⟨b, h1S, h1F, h1I⟩ := h1 a
  obtain ⟨c, h2S, h2F, h2I⟩ := h2 b
  exact ⟨c, h1S.trans h2S, h1F.trans h2F, h1I.trans h2I⟩

theorem main : ∀ (m : ℕ) (Ls : LearningSequence n), Ls.L = m →
    ∃ Ls' : LearningSequence n, IsNormalised Ls' ∧ Ls'.L ≤ Ls.L ∧ Corr Ls' Ls := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Ls hm
    by_cases hN : IsNormalised Ls
    · exact ⟨Ls, hN, le_rfl, fun a => ⟨a, rfl, rfl, rfl⟩⟩
    · unfold IsNormalised at hN
      simp only [not_forall, not_not] at hN
      obtain ⟨i, hF, hc⟩ := hN
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc
      have hji := j_lt Ls i j hj
      have h2 := L_ge Ls i j hji
      obtain ⟨Ls', hN', hL', hC'⟩ :=
        ih (remove Ls i j hF hj).L (by show Ls.L - 1 < m; omega) (remove Ls i j hF hj) rfl
      refine ⟨Ls', hN', hL'.trans (by show Ls.L - 1 ≤ Ls.L; omega), corr_trans hC' ?_⟩
      exact remove_corr Ls i j hF hj

lemma S_injOn (Ls : LearningSequence n) (i : Fin Ls.L) :
    ∀ x ∈ Ls.I i, ∀ y ∈ Ls.I i, Ls.S x = Ls.S y → x = y := by
  intro x hx y hy hxy
  by_contra hne
  have hd := Ls.S_disjoint i x hx y hy hne
  rw [hxy, Finset.disjoint_self_iff_empty] at hd
  obtain ⟨v, hv⟩ := Ls.S_nonempty y
  rw [hd] at hv; simp at hv

lemma aR_rr (Ls : LearningSequence n) (d χ : ℕ) (G : SimpleGraph (Fin n)) (i : Fin Ls.L) :
    aR d Ls (rr G χ Ls) i = (Ls.F i).card +
      ∑ X ∈ (Ls.I i).image Ls.S, Nat.clog d (χ ^ (cut G X).card) := by
  unfold aR rr
  rw [Finset.sum_image (S_injOn Ls i)]

lemma lc_le {A B : LearningSequence n} (h : Corr A B) (d : ℕ) (G : SimpleGraph (Fin n)) (χ : ℕ) :
    lcSeq d A (rr G χ A) ≤ lcSeq d B (rr G χ B) := by
  unfold lcSeq
  apply Finset.sup_le
  intro a _
  obtain ⟨b, hS, hF, hI⟩ := h a
  have e : aR d A (rr G χ A) a + Nat.clog d (rr G χ A a) =
      aR d B (rr G χ B) b + Nat.clog d (rr G χ B b) := by
    rw [aR_rr, aR_rr, hF, hI]
    unfold rr; rw [hS]
  rw [e]
  exact Finset.le_sup (f := fun i => aR d B (rr G χ B) i + Nat.clog d (rr G χ B i))
    (Finset.mem_univ b)

end AgnosticTNS.Aux.NRMpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.NRMpf in
theorem solution {n : ℕ} (Ls : LearningSequence n) :
    ∃ Ls' : LearningSequence n, IsNormalised Ls' ∧ Ls'.L ≤ Ls.L ∧
      (∀ i' : Fin Ls'.L, ∃ i : Fin Ls.L, Ls'.S i' = Ls.S i ∧ Ls'.F i' = Ls.F i ∧
        (Ls'.I i').image Ls'.S = (Ls.I i).image Ls.S) ∧
      ∀ (d : ℕ) (G : SimpleGraph (Fin n)) (χ : ℕ), lcSeq d Ls' (rr G χ Ls') ≤ lcSeq d Ls (rr G χ Ls) := by
  obtain ⟨Ls', hN, hL, hC⟩ := main Ls.L Ls rfl
  exact ⟨Ls', hN, hL, hC, fun d G χ => lc_le hC d G χ⟩
