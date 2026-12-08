-- Prove2me | solution 1 for LocalDecodersFT.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:59:40.926364+00:00
-- url     : https://prove2.me/submissions/2926cd35-cb86-4e91-a076-77f2c20bfe21

import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

/- Solution for LocalDecodersFT.lemma_4_3 (Selub, Bhardwaj, Lake, arXiv:2609.11457v2). No reused code. -/
namespace LocalDecodersFT
open RepState

lemma rp_z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

open Classical


lemma rp_run_succ (q : ℕ) (E : ℤ → ZMod 2) (t : ℕ) :
    repRun q E (t + 1) = repStep q t (repRun q E t) := by
  simp [repRun, repRunFrom]

lemma rp_step_s (q t : ℕ) (st : RepState) (x : ℤ) :
    (repStep q t st).s x = st.s x + (if st.moves x then 1 else 0) +
      (if st.moves (x + 1) then 1 else 0) := by
  simp only [RepState.s, repStep]
  ring

lemma rp_step_m (q t : ℕ) (st : RepState) (x : ℤ) (h : st.s x = 1 ∨ st.moves (x + 1) ∨
    (st.s x = 0 ∧ st.m x = true ∧ st.m (x - 1) = true)) : (repStep q t st).m x = true := by
  simp only [repStep, decide_eq_true_eq]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- a surviving defect is a defect at its next position -/
lemma rp_survive_s (q t : ℕ) (st : RepState) (x : ℤ) (h : st.survives x) :
    (repStep q t st).s (st.next x) = 1 := by
  classical
  rcases h with ⟨hm, hns⟩ | ⟨⟨hs, hnm⟩, hnm1⟩
  · have hnext : st.next x = x - 1 := by simp [RepState.next, hm]
    rw [hnext, rp_step_s, sub_add_cancel x (1 : ℤ), if_pos hm]
    by_cases hm1 : st.moves (x - 1)
    · rw [if_pos hm1, hm1.1]; rfl
    · rw [if_neg hm1]
      have : st.s (x - 1) = 0 := by
        rcases rp_z2 (st.s (x - 1)) with h0 | h1
        · exact h0
        · exact absurd ⟨h1, hm1⟩ hns
      rw [this]; rfl
  · have hnext : st.next x = x := by simp [RepState.next, hnm]
    rw [hnext, rp_step_s, if_neg hnm, if_neg hnm1, hs]; rfl

lemma rp_wl_s (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ) (hX : IsRepWorldline (repRun q E) X T)
    (t : ℕ) (ht : t ≤ T) : (repRun q E t).s (X t) = 1 := by
  cases t with
  | zero => exact hX.1
  | succ t =>
    obtain ⟨hsv, hnx⟩ := hX.2 t (by omega)
    rw [hnx, rp_run_succ]
    exact rp_survive_s q t _ _ hsv

lemma rp_wl_next (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ) (hX : IsRepWorldline (repRun q E) X T)
    (t : ℕ) (ht : t < T) : X (t + 1) = X t ∨ X (t + 1) = X t - 1 := by
  classical
  rw [(hX.2 t ht).2, RepState.next]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- the message at the worldline position at time `t ≥ 1` -/
lemma rp_wl_m (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ) (hX : IsRepWorldline (repRun q E) X T)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) : (repRun q E t).m (X t) = true := by
  classical
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨hsv, hnx⟩ := hX.2 t (by omega)
  rw [rp_run_succ, hnx]
  apply rp_step_m
  by_cases hm : (repRun q E t).moves (X t)
  · have : (repRun q E t).next (X t) = X t - 1 := by simp [RepState.next, hm]
    rw [this, sub_add_cancel (X t) (1 : ℤ)]
    exact Or.inr (Or.inl hm)
  · have : (repRun q E t).next (X t) = X t := by simp [RepState.next, hm]
    rw [this]
    exact Or.inl (rp_wl_s q E X T hX t (by omega))


theorem rp_lemma_4_3 (q : ℕ) (_hq : 2 ≤ q) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (repRun q E t).m (X t) = true ∧ (repRun q E (t + 1)).m (X t) = true := by
  refine ⟨rp_wl_m q E X T hX t ht1 htT, ?_⟩
  rw [rp_run_succ]
  exact rp_step_m q t _ _ (Or.inl (rp_wl_s q E X T hX t htT))

lemma rp_interval (q : ℕ) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t : ℕ) (ht1 : 1 ≤ t) :
    ∀ k : ℕ, t + k ≤ T → ∀ y, X (t + k) ≤ y → y ≤ X t → (repRun q E (t + k)).m y = true := by
  intro k
  induction k with
  | zero =>
    intro hT y hy1 hy2
    have : y = X t := le_antisymm hy2 (by simpa using hy1)
    subst this
    simpa using rp_wl_m q E X T hX t ht1 (by simpa using hT)
  | succ k ih =>
    intro hT y hy1 hy2
    have hmove := rp_wl_next q E X T hX (t + k) (by omega)
    rw [← add_assoc] at hy1 ⊢
    by_cases hyX : y = X (t + k + 1)
    · subst hyX
      exact rp_wl_m q E X T hX (t + k + 1) (by omega) hT
    · have hge : X (t + k) ≤ y := by rcases hmove with h | h <;> omega
      have hm := ih (by omega) y hge hy2
      rw [rp_run_succ]
      apply rp_step_m
      by_cases hyk : y = X (t + k)
      · subst hyk
        exact Or.inl (rp_wl_s q E X T hX (t + k) (by omega))
      · have hm1 := ih (by omega) (y - 1) (by omega) (by omega)
        rcases rp_z2 ((repRun q E (t + k)).s y) with h0 | h1
        · exact Or.inr (Or.inr ⟨h0, hm, hm1⟩)
        · exact Or.inl h1

theorem rp_lemma_4_4 (q : ℕ) (_hq : 2 ≤ q) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t t' : ℕ) (ht1 : 1 ≤ t) (htt' : t ≤ t')
    (ht'T : t' ≤ T) : (repRun q E t').m (X t) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t' = t + k := ⟨t' - t, by omega⟩
  have hle : ∀ j : ℕ, t + j ≤ T → X (t + j) ≤ X t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := rp_wl_next q E X T hX (t + j) (by omega)
      have := ih (by omega)
      rw [← add_assoc]
      omega
  exact rp_interval q E X T hX t ht1 k ht'T (X t) (hle k ht'T) le_rfl

theorem rp_prop_4_2 (q : ℕ) (_hq : 2 ≤ q) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t : ℕ) (ht : t < T) :
    X (t + 1) = X t ∨ X (t + 1) = X t - 1 :=
  rp_wl_next q E X T hX t ht

/-- new defects inject into old defects -/
lemma rp_defects_le (q t : ℕ) (st : RepState) :
    {x : ℤ | (repStep q t st).s x = 1}.encard ≤ {x : ℤ | st.s x = 1}.encard := by
  let f : ℤ → ℤ := fun x => if st.moves (x + 1) then x + 1 else x
  have hmaps : Set.MapsTo f {x | (repStep q t st).s x = 1} {x | st.s x = 1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, rp_step_s] at hx ⊢
    by_cases h1 : st.moves (x + 1)
    · simp only [f, if_pos h1]; exact h1.1
    · simp only [f, if_neg h1]
      rw [if_neg h1, add_zero] at hx
      by_cases h0 : st.moves x
      · rw [if_pos h0, h0.1] at hx; exact absurd hx (by decide)
      · rwa [if_neg h0, add_zero] at hx
  have hinj : Set.InjOn f {x | (repStep q t st).s x = 1} := by
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, rp_step_s] at hx hy
    by_contra hne
    have key : ∀ a b : ℤ, (repStep q t st).s b = 1 → st.moves (a + 1) → ¬ st.moves (b + 1) →
        a + 1 = b → False := by
      intro a b hb ha hnb hab
      subst hab
      rw [rp_step_s, if_pos ha, if_neg hnb, ha.1] at hb
      exact absurd hb (by decide)
    simp only [f] at hxy
    by_cases hx1 : st.moves (x + 1) <;> by_cases hy1 : st.moves (y + 1) <;>
      simp only [hx1, hy1, if_true, if_false] at hxy
    · exact hne (by omega)
    · exact key x y (by rw [rp_step_s]; exact hy) hx1 hy1 hxy
    · exact key y x (by rw [rp_step_s]; exact hx) hy1 hx1 hxy.symm
    · exact hne hxy
  calc {x : ℤ | (repStep q t st).s x = 1}.encard
      = (f '' {x | (repStep q t st).s x = 1}).encard := (hinj.encard_image).symm
    _ ≤ _ := Set.encard_le_encard (hmaps.image_subset)

theorem rp_prop_4_1 (q : ℕ) (_hq : 2 ≤ q) (E : Finset ℤ) (t : ℕ) :
    {x : ℤ | (repRun q (finIndicator E) (t + 1)).s x = 1}.encard ≤
      {x : ℤ | (repRun q (finIndicator E) t).s x = 1}.encard := by
  rw [rp_run_succ]
  exact rp_defects_le q t _

end LocalDecodersFT

open LocalDecodersFT

theorem solution (q : ℕ) (hq : 2 ≤ q) (E : ℤ → ZMod 2) (X : ℕ → ℤ) (T : ℕ)
    (hX : IsRepWorldline (repRun q E) X T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (repRun q E t).m (X t) = true ∧ (repRun q E (t + 1)).m (X t) = true :=
  rp_lemma_4_3 q hq E X T hX t ht1 htT
