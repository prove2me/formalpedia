-- Prove2me | solution 1 for LocalDecodersFT.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T11:07:08.110521+00:00
-- url     : https://prove2.me/submissions/2b12579b-78d5-4d5c-bcad-0d3235f8b71e

import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

/- Solution for LocalDecodersFT.proposition_5_1 (Selub, Bhardwaj, Lake, arXiv:2609.11457v2). No reused code. -/
namespace LocalDecodersFT
open ToricState

lemma tr_z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma tr_11 : (1 : ZMod 2) + 1 = 0 := by decide
lemma tr_01 : (0 : ZMod 2) ≠ 1 := by decide

open Classical

lemma tr_run_succ (q : ℕ) (Ex Ey : Z2 → ZMod 2) (t : ℕ) :
    toricRun q Ex Ey (t + 1) = toricStep q t (toricRun q Ex Ey t) := by
  simp [toricRun, toricRunFrom]

lemma tr_step_m_hot (q t : ℕ) (st : ToricState) (ch : Chan) (r : Z2)
    (h : st.s r = 1 ∨ st.incoming (t % q) r) : (toricStep q t st).m ch r = true := by
  simp only [toricStep, toricStepClk, toricStepWith]
  have h' : st.s r = 1 ∨ incomingS st.s st (t % q) r := h
  rw [if_pos h']

lemma tr_step_m_keep (q t : ℕ) (st : ToricState) (ch : Chan) (r : Z2)
    (hm : st.m ch r = true) (h00 : st.m .c00 r = true)
    (hn : st.m .c00 (r - xhat) = true ∨ st.m .c00 (r - yhat) = true) :
    (toricStep q t st).m ch r = true := by
  by_cases hh : st.s r = 1 ∨ st.incoming (t % q) r
  · exact tr_step_m_hot q t st ch r hh
  have htoom : st.toom .c00 r = true := by
    simp only [ToricState.toom, Chan.srcX, Chan.srcY, Chan.i, Chan.j, if_true, h00, Bool.true_and]
    rcases hn with h | h <;> simp [h]
  simp only [toricStep, toricStepClk, toricStepWith]
  have hh' : ¬ (st.s r = 1 ∨ incomingS st.s st (t % q) r) := hh
  rw [if_neg hh', if_neg (by simp [hm])]
  split_ifs with hc
  · exact htoom
  · simp [h00, htoom]

lemma tr_wl_next (q : ℕ) (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline q (toricRun q Ex Ey) X T) (t : ℕ) (ht : t < T) :
    X (t + 1) = X t ∨ X (t + 1) = X t - xhat ∨ X (t + 1) = X t - yhat := by
  rw [(hX.2 t ht).2, ToricState.next]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

lemma tr_wl_s (q : ℕ) (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline q (toricRun q Ex Ey) X T) (t : ℕ) (ht : t < T) :
    (toricRun q Ex Ey t).s (X t) = 1 := by
  rcases (hX.2 t ht).1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h.1
  · exact h.1
  · exact h.1

lemma tr_wl_m (q : ℕ) (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline q (toricRun q Ex Ey) X T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (ch : Chan) : (toricRun q Ex Ey t).m ch (X t) = true := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨-, hnx⟩ := hX.2 t (by omega)
  rw [tr_run_succ, hnx]
  apply tr_step_m_hot
  simp only [ToricState.next]
  split_ifs with hL hD
  · right; left; simpa [ToricState.movesLeft, sub_add_cancel] using hL
  · right; right; simpa [ToricState.movesDown, sub_add_cancel] using hD
  · left; exact tr_wl_s q Ex Ey X T hX t (by omega)

lemma tr_find_step (q : ℕ) (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline q (toricRun q Ex Ey) X T) (t' : ℕ) (ht' : t' < T) :
    ∀ j τ, τ + j = t' → X τ ≠ X t' →
      ∃ σ, τ < σ ∧ σ ≤ t' ∧ (X σ = X τ - xhat ∨ X σ = X τ - yhat) := by
  intro j
  induction j with
  | zero => intro τ h hne; simp at h; exact absurd (h ▸ rfl) hne
  | succ j ih =>
    intro τ h hne
    rcases tr_wl_next q Ex Ey X T hX τ (by omega) with h0 | h0 | h0
    · obtain ⟨σ, h1, h2, h3⟩ := ih (τ + 1) (by omega) (by rw [h0]; exact hne)
      exact ⟨σ, by omega, h2, by rw [← h0]; exact h3⟩
    · exact ⟨τ + 1, by omega, by omega, Or.inl h0⟩
    · exact ⟨τ + 1, by omega, by omega, Or.inr h0⟩

lemma tr_inv (q : ℕ) (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline q (toricRun q Ex Ey) X T) (t : ℕ) (ht1 : 1 ≤ t) :
    ∀ k : ℕ, t + k ≤ T → ∀ τ, t ≤ τ → τ ≤ t + k → ∀ ch,
      (toricRun q Ex Ey (t + k)).m ch (X τ) = true := by
  intro k
  induction k with
  | zero =>
    intro hT τ h1 h2 ch
    have : τ = t := by omega
    subst this
    exact tr_wl_m q Ex Ey X T hX τ ht1 (by simpa using hT) ch
  | succ k ih =>
    intro hT τ h1 h2 ch
    rw [← add_assoc] at h2 ⊢
    by_cases hτ : τ = t + k + 1
    · subst hτ; exact tr_wl_m q Ex Ey X T hX _ (by omega) hT ch
    have hτ' : τ ≤ t + k := by omega
    rw [tr_run_succ]
    by_cases hpos : X τ = X (t + k)
    · apply tr_step_m_hot
      left; rw [hpos]; exact tr_wl_s q Ex Ey X T hX _ (by omega)
    · obtain ⟨σ, hσ1, hσ2, hσ3⟩ := tr_find_step q Ex Ey X T hX (t + k) (by omega)
        (t + k - τ) τ (by omega) hpos
      have hn := ih (by omega) σ (by omega) hσ2 .c00
      apply tr_step_m_keep q _ _ ch _ (ih (by omega) τ h1 hτ' ch) (ih (by omega) τ h1 hτ' .c00)
      rcases hσ3 with h | h
      · left; rw [← h]; exact hn
      · right; rw [← h]; exact hn

theorem tr_lemma_5_4 (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (t t' : ℕ) (ht1 : 1 ≤ t) (htt' : t ≤ t')
    (ht'T : t' ≤ T) (ch : Chan) : (toricRun 3 Ex Ey t').m ch (X t) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t' = t + k := ⟨t' - t, by omega⟩
  exact tr_inv 3 Ex Ey X T hX t ht1 k ht'T t le_rfl (by omega) ch

theorem tr_prop_5_2 (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (t : ℕ) (ht : t < T) :
    X (t + 1) = X t ∨ X (t + 1) = X t - xhat ∨ X (t + 1) = X t - yhat :=
  tr_wl_next 3 Ex Ey X T hX t ht


lemma tr_step_s (q t : ℕ) (st : ToricState) (r : Z2) :
    (toricStep q t st).s r = st.s r + (if st.movesLeft (t % q) r then 1 else 0) +
      (if st.movesLeft (t % q) (r + xhat) then 1 else 0) +
      (if st.movesDown (t % q) r then 1 else 0) +
      (if st.movesDown (t % q) (r + yhat) then 1 else 0) := by
  simp only [ToricState.s, toricStep, toricStepClk, toricStepWith, ToricState.movesLeft,
    ToricState.movesDown]
  by_cases h1 : movesLeftS st.s st (t % q) r <;> by_cases h2 : movesLeftS st.s st (t % q) (r + xhat) <;>
    by_cases h3 : movesDownS st.s st (t % q) r <;> by_cases h4 : movesDownS st.s st (t % q) (r + yhat) <;>
    simp only [h1, h2, h3, h4, if_true, if_false] <;> ring

/-- a new defect with balanced incoming moves was an old, non-moving defect -/
lemma tr_caseC (q t : ℕ) (st : ToricState) (r : Z2) (h : (toricStep q t st).s r = 1)
    (hiff : st.movesLeft (t % q) (r + xhat) ↔ st.movesDown (t % q) (r + yhat)) :
    st.s r = 1 ∧ ¬ st.movesLeft (t % q) r ∧ ¬ st.movesDown (t % q) r := by
  rw [tr_step_s] at h
  have hin : ((if st.movesLeft (t % q) (r + xhat) then (1 : ZMod 2) else 0) +
      (if st.movesDown (t % q) (r + yhat) then 1 else 0)) = 0 := by
    by_cases ha : st.movesLeft (t % q) (r + xhat)
    · rw [if_pos ha, if_pos (hiff.mp ha), tr_11]
    · rw [if_neg ha, if_neg (fun hb => ha (hiff.mpr hb)), add_zero]
  have h2 : st.s r + (if st.movesLeft (t % q) r then 1 else 0) +
      (if st.movesDown (t % q) r then 1 else 0) = 1 := by
    linear_combination h - hin
  by_cases hL : st.movesLeft (t % q) r
  · have hD : ¬ st.movesDown (t % q) r := fun hD => hD.2.2.1 hL
    rw [if_pos hL, if_neg hD, hL.1, tr_11, add_zero] at h2
    exact absurd h2 tr_01
  by_cases hD : st.movesDown (t % q) r
  · rw [if_neg hL, if_pos hD, hD.1, add_zero, tr_11] at h2
    exact absurd h2 tr_01
  rw [if_neg hL, if_neg hD, add_zero, add_zero] at h2
  exact ⟨h2, hL, hD⟩

lemma tr_defects_le (q t : ℕ) (st : ToricState) :
    {r : Z2 | (toricStep q t st).s r = 1}.encard ≤ {r : Z2 | st.s r = 1}.encard := by
  set c := t % q
  let f : Z2 → Z2 := fun r =>
    if st.movesLeft c (r + xhat) ∧ ¬ st.movesDown c (r + yhat) then r + xhat
    else if st.movesDown c (r + yhat) ∧ ¬ st.movesLeft c (r + xhat) then r + yhat else r
  have hC : ∀ r, ¬ (st.movesLeft c (r + xhat) ∧ ¬ st.movesDown c (r + yhat)) →
      ¬ (st.movesDown c (r + yhat) ∧ ¬ st.movesLeft c (r + xhat)) →
      (st.movesLeft c (r + xhat) ↔ st.movesDown c (r + yhat)) := by
    intro r h1 h2; constructor
    · intro a; by_contra b; exact h1 ⟨a, b⟩
    · intro b; by_contra a; exact h2 ⟨b, a⟩
  have hmaps : Set.MapsTo f {r | (toricStep q t st).s r = 1} {r | st.s r = 1} := by
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    simp only [f]
    split_ifs with h1 h2
    · exact h1.1.1
    · exact h2.1.1
    · exact (tr_caseC q t st r hr (hC r h1 h2)).1
  have hinj : Set.InjOn f {r | (toricStep q t st).s r = 1} := by
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    simp only [f] at hab
    by_cases A1 : st.movesLeft c (a + xhat) ∧ ¬ st.movesDown c (a + yhat)
    · by_cases B1 : st.movesLeft c (b + xhat) ∧ ¬ st.movesDown c (b + yhat)
      · rw [if_pos A1, if_pos B1] at hab; exact add_right_cancel hab
      by_cases B2 : st.movesDown c (b + yhat) ∧ ¬ st.movesLeft c (b + xhat)
      · rw [if_pos A1, if_neg B1, if_pos B2] at hab
        exact absurd (hab ▸ A1.1) B2.1.2.2.1
      · rw [if_pos A1, if_neg B1, if_neg B2] at hab
        exact absurd (hab ▸ A1.1) (tr_caseC q t st b hb (hC b B1 B2)).2.1
    by_cases A2 : st.movesDown c (a + yhat) ∧ ¬ st.movesLeft c (a + xhat)
    · by_cases B1 : st.movesLeft c (b + xhat) ∧ ¬ st.movesDown c (b + yhat)
      · rw [if_neg A1, if_pos A2, if_pos B1] at hab
        exact absurd (hab.symm ▸ B1.1) A2.1.2.2.1
      by_cases B2 : st.movesDown c (b + yhat) ∧ ¬ st.movesLeft c (b + xhat)
      · rw [if_neg A1, if_pos A2, if_neg B1, if_pos B2] at hab; exact add_right_cancel hab
      · rw [if_neg A1, if_pos A2, if_neg B1, if_neg B2] at hab
        exact absurd (hab ▸ A2.1) (tr_caseC q t st b hb (hC b B1 B2)).2.2
    have Ca := tr_caseC q t st a ha (hC a A1 A2)
    by_cases B1 : st.movesLeft c (b + xhat) ∧ ¬ st.movesDown c (b + yhat)
    · rw [if_neg A1, if_neg A2, if_pos B1] at hab
      exact absurd (hab ▸ B1.1) Ca.2.1
    by_cases B2 : st.movesDown c (b + yhat) ∧ ¬ st.movesLeft c (b + xhat)
    · rw [if_neg A1, if_neg A2, if_neg B1, if_pos B2] at hab
      exact absurd (hab ▸ B2.1) Ca.2.2
    · rw [if_neg A1, if_neg A2, if_neg B1, if_neg B2] at hab; exact hab
  calc {r : Z2 | (toricStep q t st).s r = 1}.encard
      = (f '' {r | (toricStep q t st).s r = 1}).encard := (hinj.encard_image).symm
    _ ≤ _ := Set.encard_le_encard (hmaps.image_subset)

end LocalDecodersFT

open LocalDecodersFT

theorem solution (Ex Ey : Finset Z2) (t : ℕ) :
    {r : Z2 | (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) (t + 1)).s r = 1}.encard ≤
      {r : Z2 | (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s r = 1}.encard := by
  rw [tr_run_succ]
  exact tr_defects_le 3 t _
