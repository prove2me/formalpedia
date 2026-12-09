-- Prove2me | solution 1 for Cycbp.bval_inj
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:10:37.738236+00:00
-- url     : https://prove2.me/submissions/c785a0ed-eb5e-4a05-98ff-a132ff529267

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

set_option linter.unusedSimpArgs false

open SimpleGraph

private lemma val_mem {b : Cycbp.Blk} {t : ℕ} (ht : t < b.len) :
    b.lo ≤ b.val t ∧ b.val t ≤ b.hi := by
  have htI : (t : ℤ) < (b.len : ℤ) := by exact_mod_cast ht
  unfold Cycbp.Blk.lo Cycbp.Blk.hi Cycbp.Blk.val
  cases hup : b.up <;> simp [hup] <;> omega

private lemma exists_mem {bs : List Cycbp.Blk} {t : ℕ} (ht : t < Cycbp.btot bs) :
    ∃ b ∈ bs, b.lo ≤ Cycbp.bval bs t ∧ Cycbp.bval bs t ≤ b.hi := by
  induction bs generalizing t with
  | nil => simp [Cycbp.btot] at ht
  | cons b bs ih =>
    have ht' : t < b.len + Cycbp.btot bs := ht
    by_cases h : t < b.len
    · refine ⟨b, by simp, ?_⟩
      have e : Cycbp.bval (b :: bs) t = b.val t := by simp [Cycbp.bval, h]
      rw [e]
      exact val_mem h
    · have ht2 : t - b.len < Cycbp.btot bs := by omega
      obtain ⟨b', hb', hlo, hhi⟩ := ih ht2
      have e : Cycbp.bval (b :: bs) t = Cycbp.bval bs (t - b.len) := by
        simp [Cycbp.bval, h]
      exact ⟨b', List.mem_cons_of_mem b hb', by rw [e]; exact hlo, by rw [e]; exact hhi⟩

theorem solution : ∀ (bs : List Cycbp.Blk), bs.Pairwise Cycbp.Disj → ∀ t₁ t₂, t₁ < Cycbp.btot bs → t₂ < Cycbp.btot bs →
    Cycbp.bval bs t₁ = Cycbp.bval bs t₂ → t₁ = t₂ := by
  intro bs
  induction bs with
  | nil =>
    intro _ t₁ _ ht₁ _ _
    simp [Cycbp.btot] at ht₁
  | cons b bs ih =>
    intro hpair t₁ t₂ ht₁ ht₂ heq
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail⟩ := hpair
    have ht₁' : t₁ < b.len + Cycbp.btot bs := ht₁
    have ht₂' : t₂ < b.len + Cycbp.btot bs := ht₂
    by_cases h₁ : t₁ < b.len <;> by_cases h₂ : t₂ < b.len
    · have e₁ : Cycbp.bval (b :: bs) t₁ = b.val t₁ := by simp [Cycbp.bval, h₁]
      have e₂ : Cycbp.bval (b :: bs) t₂ = b.val t₂ := by simp [Cycbp.bval, h₂]
      rw [e₁, e₂] at heq
      unfold Cycbp.Blk.val at heq
      cases hup : b.up <;> simp [hup] at heq <;> omega
    · exfalso
      have e₁ : Cycbp.bval (b :: bs) t₁ = b.val t₁ := by simp [Cycbp.bval, h₁]
      have e₂ : Cycbp.bval (b :: bs) t₂ = Cycbp.bval bs (t₂ - b.len) := by
        simp [Cycbp.bval, h₂]
      rw [e₁, e₂] at heq
      have ht₂'' : t₂ - b.len < Cycbp.btot bs := by omega
      obtain ⟨b', hb', hlo, hhi⟩ := exists_mem ht₂''
      have hd : Cycbp.Disj b b' := hhead b' hb'
      obtain ⟨_, hhi₁⟩ := val_mem h₁
      unfold Cycbp.Disj at hd
      rcases hd with hd | hd <;> omega
    · exfalso
      have e₁ : Cycbp.bval (b :: bs) t₁ = Cycbp.bval bs (t₁ - b.len) := by
        simp [Cycbp.bval, h₁]
      have e₂ : Cycbp.bval (b :: bs) t₂ = b.val t₂ := by simp [Cycbp.bval, h₂]
      rw [e₁, e₂] at heq
      have ht₁'' : t₁ - b.len < Cycbp.btot bs := by omega
      obtain ⟨b', hb', hlo, hhi⟩ := exists_mem ht₁''
      have hd : Cycbp.Disj b b' := hhead b' hb'
      obtain ⟨_, hhi₂⟩ := val_mem h₂
      unfold Cycbp.Disj at hd
      rcases hd with hd | hd <;> omega
    · have e₁ : Cycbp.bval (b :: bs) t₁ = Cycbp.bval bs (t₁ - b.len) := by
        simp [Cycbp.bval, h₁]
      have e₂ : Cycbp.bval (b :: bs) t₂ = Cycbp.bval bs (t₂ - b.len) := by
        simp [Cycbp.bval, h₂]
      rw [e₁, e₂] at heq
      have ht₁'' : t₁ - b.len < Cycbp.btot bs := by omega
      have ht₂'' : t₂ - b.len < Cycbp.btot bs := by omega
      have h := ih htail (t₁ - b.len) (t₂ - b.len) ht₁'' ht₂'' heq
      omega
