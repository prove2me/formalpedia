-- Prove2me | solution 1 for LocalDecodersFT.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:12:40.005871+00:00
-- url     : https://prove2.me/submissions/a1227c9c-da74-4b81-819b-6824a9bb0e57

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

open Classical

/-- Indicator in `ZMod 2`. -/
noncomputable def ind (p : Prop) : ZMod 2 := if p then 1 else 0

lemma ld_s_step (q clk : ℕ) (st : ToricState) (y : Z2) :
    (toricStepClk q clk st).s y = st.s y + ind (st.movesLeft clk y) + ind (st.movesLeft clk (y + xhat))
      + ind (st.movesDown clk y) + ind (st.movesDown clk (y + yhat)) := by
  simp only [ToricState.s, toricStepClk, toricStepWith, ind, ToricState.movesLeft,
    ToricState.movesDown]
  split_ifs <;> simp only [*, if_true, if_false] <;> ring

lemma ld_left_s (st : ToricState) (clk : ℕ) (r : Z2) (h : st.movesLeft clk r) : st.s r = 1 := h.1
lemma ld_down_s (st : ToricState) (clk : ℕ) (r : Z2) (h : st.movesDown clk r) : st.s r = 1 := h.1
lemma ld_down_not_left (st : ToricState) (clk : ℕ) (r : Z2) (h : st.movesDown clk r) :
    ¬ st.movesLeft clk r := h.2.2.1

lemma ld_z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact hz a

/-- A defect that survives a step is again a defect at its next position. -/
lemma ld_survive_s (q clk : ℕ) (st : ToricState) (r : Z2) (hs : st.s r = 1)
    (hsv : st.survives clk r) : (toricStepClk q clk st).s (st.next clk r) = 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases hsv with ⟨hL, hst, hD⟩ | ⟨hD, hst, hL⟩ | ⟨hst, hiff⟩
  · have hn : st.next clk r = r - xhat := by simp [ToricState.next, hL]
    rw [hn, ld_s_step, sub_add_cancel]
    simp only [ind, if_pos hL, if_neg hD]
    rcases ld_z2 (st.s (r - xhat)) with h0 | h1
    · have : ¬ st.movesLeft clk (r - xhat) := fun h => by rw [ld_left_s _ _ _ h] at h0; exact absurd h0 (by decide)
      have : ¬ st.movesDown clk (r - xhat) := fun h => by rw [ld_down_s _ _ _ h] at h0; exact absurd h0 (by decide)
      simp [*]
    · simp only [ToricState.stays, not_and, not_not] at hst
      by_cases hl : st.movesLeft clk (r - xhat)
      · have : ¬ st.movesDown clk (r - xhat) := fun h => ld_down_not_left _ _ _ h hl
        simp only [if_pos hl, if_neg this, h1]; decide
      · have hd := hst h1 hl
        simp only [if_pos hd, if_neg hl, h1]; decide
  · have hnl := ld_down_not_left _ _ _ hD
    have hn : st.next clk r = r - yhat := by simp [ToricState.next, hnl, hD]
    rw [hn, ld_s_step, sub_add_cancel]
    simp only [ind, if_pos hD, if_neg hL]
    rcases ld_z2 (st.s (r - yhat)) with h0 | h1
    · have : ¬ st.movesLeft clk (r - yhat) := fun h => by rw [ld_left_s _ _ _ h] at h0; exact absurd h0 (by decide)
      have : ¬ st.movesDown clk (r - yhat) := fun h => by rw [ld_down_s _ _ _ h] at h0; exact absurd h0 (by decide)
      simp [*]
    · simp only [ToricState.stays, not_and, not_not] at hst
      by_cases hl : st.movesLeft clk (r - yhat)
      · have : ¬ st.movesDown clk (r - yhat) := fun h => ld_down_not_left _ _ _ h hl
        simp only [if_pos hl, if_neg this, h1]; decide
      · have hd := hst h1 hl
        simp only [if_pos hd, if_neg hl, h1]; decide
  · obtain ⟨_, hnl, hnd⟩ := hst
    have hn : st.next clk r = r := by simp [ToricState.next, hnl, hnd]
    rw [hn, ld_s_step]
    simp only [ind, if_neg hnl, if_neg hnd, hs]
    by_cases hl : st.movesLeft clk (r + xhat)
    · simp only [if_pos hl, if_pos (hiff.mp hl)]; decide
    · simp only [if_neg hl, if_neg (fun h => hl (hiff.mpr h))]; decide

lemma ld_run_succ (q : ℕ) (Ex Ey : Z2 → ZMod 2) (t : ℕ) :
    toricRun q Ex Ey (t + 1) = toricStepClk q (t % q) (toricRun q Ex Ey t) := by
  simp [toricRun, toricRunFrom, toricStep]

lemma ld_inv (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) : ∀ t ≤ T, (toricRun 3 Ex Ey t).s (X t) = 1 := by
  intro t
  induction t with
  | zero => intro _; exact hX.1
  | succ t ih =>
    intro ht
    obtain ⟨hsv, hnext⟩ := hX.2 t (by omega)
    rw [hnext, ld_run_succ]
    exact ld_survive_s _ _ _ _ (ih (by omega)) hsv

/-- After a step, every site whose syndrome was 1 carries all messages. -/
lemma ld_m_of_s (q clk : ℕ) (st : ToricState) (r : Z2) (hs : st.s r = 1) (ch : Chan) :
    (toricStepClk q clk st).m ch r = true := by
  simp [toricStepClk, toricStepWith, hs]

theorem ld_lemma_5_3 (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (ch : Chan) :
    (toricRun 3 Ex Ey t).m ch (X t) = true ∧ (toricRun 3 Ex Ey (t + 1)).m ch (X t) = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    obtain ⟨_, hnext⟩ := hX.2 u (by omega)
    have hs := ld_inv Ex Ey X T hX u (by omega)
    rw [hnext, ld_run_succ]
    set st := toricRun 3 Ex Ey u
    by_cases hL : st.movesLeft (u % 3) (X u)
    · have hn : st.next (u % 3) (X u) = X u - xhat := by simp [ToricState.next, hL]
      rw [hn]
      have hinc : st.incomingS st.s (u % 3) (X u - xhat) := Or.inl (by rw [sub_add_cancel]; exact hL)
      simp [toricStepClk, toricStepWith, hinc]
    · by_cases hD : st.movesDown (u % 3) (X u)
      · have hn : st.next (u % 3) (X u) = X u - yhat := by simp [ToricState.next, hL, hD]
        rw [hn]
        have hinc : st.incomingS st.s (u % 3) (X u - yhat) :=
          Or.inr (by rw [sub_add_cancel]; exact hD)
        simp [toricStepClk, toricStepWith, hinc]
      · have hn : st.next (u % 3) (X u) = X u := by simp [ToricState.next, hL, hD]
        rw [hn]
        exact ld_m_of_s _ _ _ _ hs ch
  · rw [ld_run_succ]
    exact ld_m_of_s _ _ _ _ (ld_inv Ex Ey X T hX t htT) ch

end LocalDecodersFT

theorem solution (Ex Ey : LocalDecodersFT.Z2 → ZMod 2) (X : ℕ → LocalDecodersFT.Z2) (T : ℕ)
    (hX : LocalDecodersFT.IsToricWorldline 3 (LocalDecodersFT.toricRun 3 Ex Ey) X T) (t : ℕ)
    (ht1 : 1 ≤ t) (htT : t ≤ T) (ch : LocalDecodersFT.Chan) :
    (LocalDecodersFT.toricRun 3 Ex Ey t).m ch (X t) = true ∧
      (LocalDecodersFT.toricRun 3 Ex Ey (t + 1)).m ch (X t) = true :=
  LocalDecodersFT.ld_lemma_5_3 Ex Ey X T hX t ht1 htT ch
