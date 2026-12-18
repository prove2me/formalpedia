-- Prove2me | solution 1 for LocalDecodersFT.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:25:43.900588+00:00
-- url     : https://prove2.me/submissions/84b559d6-a1e8-4668-94e4-999c15b2d29c

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA
import Theorems.hex_b6.hex_fe.Thm_LocalDecodersFT_lemma_5_4
import Theorems.hex_3f.hex_7e.Thm_LocalDecodersFT_lemma_5_5
import Theorems.hex_c4.hex_62.Thm_LocalDecodersFT_lemma_5_7
import Theorems.hex_9e.hex_44.Thm_LocalDecodersFT_proposition_5_2

open LocalDecodersFT

namespace T58

open ToricState Classical

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma run_succ (q : ℕ) (Ex Ey : Z2 → ZMod 2) (t : ℕ) :
    toricRun q Ex Ey (t + 1) = toricStep q t (toricRun q Ex Ey t) := by
  simp [toricRun, toricRunFrom]

lemma step_s (q clk : ℕ) (st : ToricState) (r : Z2) :
    (toricStepClk q clk st).s r = st.s r + (if st.movesLeft clk r then 1 else 0) +
      (if st.movesLeft clk (r + xhat) then 1 else 0) + (if st.movesDown clk r then 1 else 0) +
      (if st.movesDown clk (r + yhat) then 1 else 0) := by
  simp only [ToricState.s, toricStepClk, toricStepWith, ToricState.movesLeft,
    ToricState.movesDown]
  by_cases h1 : st.movesLeftS st.s clk r <;> by_cases h2 : st.movesLeftS st.s clk (r + xhat) <;>
    by_cases h3 : st.movesDownS st.s clk r <;> by_cases h4 : st.movesDownS st.s clk (r + yhat) <;>
    simp only [h1, h2, h3, h4, if_true, if_false] <;> ring

lemma step_Ex (q clk : ℕ) (st : ToricState) : (toricStepClk q clk st).Ex = st.Ex := rfl
lemma step_Ey (q clk : ℕ) (st : ToricState) : (toricStepClk q clk st).Ey = st.Ey := rfl

lemma step_ex (q clk : ℕ) (st : ToricState) (r : Z2) :
    (toricStepClk q clk st).ex r = st.ex r + (if st.movesLeft clk r then 1 else 0) := rfl

lemma step_ey (q clk : ℕ) (st : ToricState) (r : Z2) :
    (toricStepClk q clk st).ey r = st.ey r + (if st.movesDown clk r then 1 else 0) := rfl

/-- a new defect comes from an old defect at the same site or from a move into the site -/
lemma new_defect (q clk : ℕ) (st : ToricState) (r : Z2) (h : (toricStepClk q clk st).s r ≠ 0) :
    st.s r ≠ 0 ∨ st.movesLeft clk (r + xhat) ∨ st.movesDown clk (r + yhat) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hl : ¬ st.movesLeft clk r := fun hm => by rw [hm.1] at h0; exact absurd h0 (by decide)
  have hd : ¬ st.movesDown clk r := fun hm => by rw [hm.1] at h0; exact absurd h0 (by decide)
  apply h
  rw [step_s, if_neg hl, if_neg h1, if_neg hd, if_neg h2, h0]
  ring

/-- the possible reasons for a message after a step -/
lemma new_m (q clk : ℕ) (st : ToricState) (ch : Chan) (r : Z2)
    (h : (toricStepClk q clk st).m ch r = true) :
    (st.s r = 1 ∨ st.incoming clk r) ∨
      (st.m ch (ch.srcX r) = true ∨ st.m ch (ch.srcY r) = true) ∨ st.m ch r = true := by
  simp only [toricStepClk, toricStepWith] at h
  by_cases h1 : st.s r = 1 ∨ st.incomingS st.s clk r
  · exact Or.inl h1
  · rw [if_neg h1] at h
    by_cases h2 : st.m ch r = false
    · rw [if_pos h2] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact Or.inr (Or.inl h.1)
    · simp only [Bool.not_eq_false] at h2
      exact Or.inr (Or.inr h2)

/-- a present message whose `srcX` neighbour carries the same message persists -/
lemma keep_m (q clk : ℕ) (st : ToricState) (ch : Chan) (r : Z2) (h1 : st.m ch r = true)
    (h2 : st.m ch (ch.srcX r) = true ∨ st.m ch (ch.srcY r) = true) :
    (toricStepClk q clk st).m ch r = true := by
  simp only [toricStepClk, toricStepWith]
  split_ifs with ha hb hc
  · rfl
  · rw [h1] at hb; exact absurd hb (by decide)
  · subst hc
    unfold ToricState.toom
    rcases h2 with h2 | h2 <;> simp [h1, h2]
  · unfold ToricState.toom
    rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- an absent message grows from a neighbour at a growth step -/
lemma grow_m (q clk : ℕ) (st : ToricState) (ch : Chan) (r : Z2)
    (h2 : st.m ch (ch.srcX r) = true ∨ st.m ch (ch.srcY r) = true) (hclk : clk + 2 ≤ q) :
    (toricStepClk q clk st).m ch r = true := by
  by_cases h1 : st.m ch r = true
  · exact keep_m q clk st ch r h1 h2
  · simp only [Bool.not_eq_true] at h1
    simp only [toricStepClk, toricStepWith]
    split_ifs with ha
    · rfl
    · rcases h2 with h2 | h2 <;> simp [h2, hclk]

lemma no_move_left (st : ToricState) (clk : ℕ) (hc : clk ≠ 0) (r : Z2) :
    ¬ st.movesLeft clk r := fun h => hc h.2.1

lemma no_move_down (st : ToricState) (clk : ℕ) (hc : clk ≠ 0) (r : Z2) :
    ¬ st.movesDown clk r := fun h => hc h.2.1

/-- at a non-zero clock the syndrome does not change -/
lemma s_const (q clk : ℕ) (st : ToricState) (hc : clk ≠ 0) (r : Z2) :
    (toricStepClk q clk st).s r = st.s r := by
  rw [step_s, if_neg (no_move_left st clk hc r), if_neg (no_move_left st clk hc _),
    if_neg (no_move_down st clk hc r), if_neg (no_move_down st clk hc _)]
  ring

@[simp] lemma xhat_fst : xhat.1 = 1 := rfl
@[simp] lemma xhat_snd : xhat.2 = 0 := rfl
@[simp] lemma yhat_fst : yhat.1 = 0 := rfl
@[simp] lemma yhat_snd : yhat.2 = 1 := rfl

@[simp] lemma srcX_c00 (r : Z2) : Chan.srcX .c00 r = r - xhat := rfl
@[simp] lemma srcY_c00 (r : Z2) : Chan.srcY .c00 r = r - yhat := rfl
@[simp] lemma srcX_c01 (r : Z2) : Chan.srcX .c01 r = r - xhat := rfl
@[simp] lemma srcY_c01 (r : Z2) : Chan.srcY .c01 r = r + yhat := rfl
@[simp] lemma srcX_c10 (r : Z2) : Chan.srcX .c10 r = r + xhat := rfl
@[simp] lemma srcY_c10 (r : Z2) : Chan.srcY .c10 r = r - yhat := rfl

lemma mem_of_ind {S : Finset Z2} {y : Z2} (h : z2Indicator S y ≠ 0) : y ∈ S := by
  unfold z2Indicator at h
  by_contra hy
  exact h (if_neg hy)

lemma init_s (Ex Ey : Z2 → ZMod 2) (p : Z2) :
    (toricRun 3 Ex Ey 0).s p = Ex p + Ex (p + xhat) + Ey p + Ey (p + yhat) := by
  simp [toricRun, toricRunFrom, ToricState.init, ToricState.s]

section box

variable (Ex Ey : Finset Z2) (x : Z2) (R : ℕ)

/-- the box containing all activity -/
def InBox (p : Z2) : Prop :=
  x.1 - R - 1 ≤ p.1 ∧ p.1 ≤ x.1 + R ∧ x.2 - R - 1 ≤ p.2 ∧ p.2 ≤ x.2 + R

/-- the box invariant -/
def BoxInv (st : ToricState) : Prop :=
  (∀ p, st.s p ≠ 0 → InBox x R p) ∧
  (∀ p, (st.m .c00 p = true ∨ st.m .c01 p = true) → x.1 - R - 1 ≤ p.1) ∧
  (∀ p, (st.m .c00 p = true ∨ st.m .c10 p = true) → x.2 - R - 1 ≤ p.2) ∧
  (∀ p, (st.ex p ≠ 0 ∨ st.ey p ≠ 0) → InBox x R p)

lemma boxInv_step (st : ToricState) (clk : ℕ) (h : BoxInv x R st) :
    BoxInv x R (toricStepClk 3 clk st) := by
  obtain ⟨hs, hmx, hmy, he⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases new_defect 3 clk st p hp with h1 | h1 | h1
    · exact hs p h1
    · have h2 := hs _ (by rw [h1.1]; decide)
      have h3 := hmx p (by
        have := h1.2.2
        simp only [add_sub_cancel_right] at this
        exact this)
      simp only [InBox, Prod.fst_add, Prod.snd_add, xhat_fst, xhat_snd] at h2 ⊢
      omega
    · have h2 := hs _ (by rw [h1.1]; decide)
      have h3 := hmy p (by
        have := h1.2.2.2
        simp only [add_sub_cancel_right] at this
        exact this)
      simp only [InBox, Prod.fst_add, Prod.snd_add, yhat_fst, yhat_snd] at h2 ⊢
      omega
  · intro p hp
    have key : ∀ ch : Chan, (ch = .c00 ∨ ch = .c01) → (toricStepClk 3 clk st).m ch p = true →
        x.1 - R - 1 ≤ p.1 := by
      intro ch hch hm
      rcases new_m 3 clk st ch p hm with (h1 | h1) | h1 | h1
      · exact (hs p (by rw [h1]; decide)).1
      · rcases h1 with h1 | h1
        · have := h1.2.2
          simp only [add_sub_cancel_right] at this
          exact hmx p this
        · have := (hs _ (by rw [h1.1]; decide)).1
          simpa using this
      · rcases hch with rfl | rfl
        · rcases h1 with h1 | h1
          · have := hmx _ (Or.inl h1); simp at this; omega
          · have := hmx _ (Or.inl h1); simpa using this
        · rcases h1 with h1 | h1
          · have := hmx _ (Or.inr h1); simp at this; omega
          · have := hmx _ (Or.inr h1); simpa using this
      · rcases hch with rfl | rfl
        · exact hmx p (Or.inl h1)
        · exact hmx p (Or.inr h1)
    rcases hp with hp | hp
    · exact key .c00 (Or.inl rfl) hp
    · exact key .c01 (Or.inr rfl) hp
  · intro p hp
    have key : ∀ ch : Chan, (ch = .c00 ∨ ch = .c10) → (toricStepClk 3 clk st).m ch p = true →
        x.2 - R - 1 ≤ p.2 := by
      intro ch hch hm
      rcases new_m 3 clk st ch p hm with (h1 | h1) | h1 | h1
      · exact (hs p (by rw [h1]; decide)).2.2.1
      · rcases h1 with h1 | h1
        · have := (hs _ (by rw [h1.1]; decide)).2.2.1
          simpa using this
        · have := h1.2.2.2
          simp only [add_sub_cancel_right] at this
          exact hmy p this
      · rcases hch with rfl | rfl
        · rcases h1 with h1 | h1
          · have := hmy _ (Or.inl h1); simpa using this
          · have := hmy _ (Or.inl h1); simp at this; omega
        · rcases h1 with h1 | h1
          · have := hmy _ (Or.inr h1); simpa using this
          · have := hmy _ (Or.inr h1); simp at this; omega
      · rcases hch with rfl | rfl
        · exact hmy p (Or.inl h1)
        · exact hmy p (Or.inr h1)
    rcases hp with hp | hp
    · exact key .c00 (Or.inl rfl) hp
    · exact key .c10 (Or.inr rfl) hp
  · intro p hp
    rw [step_ex, step_ey] at hp
    by_cases hl : st.movesLeft clk p
    · exact hs p (by rw [hl.1]; decide)
    · by_cases hd : st.movesDown clk p
      · exact hs p (by rw [hd.1]; decide)
      · rw [if_neg hl, if_neg hd, add_zero, add_zero] at hp
        exact he p hp

lemma boxInv_run (hEx : ∀ y ∈ Ex, z2dist y x ≤ R) (hEy : ∀ y ∈ Ey, z2dist y x ≤ R) :
    ∀ t, BoxInv x R (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [init_s] at hp
      have : z2Indicator Ex p ≠ 0 ∨ z2Indicator Ex (p + xhat) ≠ 0 ∨ z2Indicator Ey p ≠ 0 ∨
          z2Indicator Ey (p + yhat) ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hp
        rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
        ring
      unfold InBox
      rcases this with h | h | h | h
      · have := hEx _ (mem_of_ind h); unfold z2dist at this; omega
      · have := hEx _ (mem_of_ind h); unfold z2dist at this; simp at this; omega
      · have := hEy _ (mem_of_ind h); unfold z2dist at this; omega
      · have := hEy _ (mem_of_ind h); unfold z2dist at this; simp at this; omega
    · intro p hp
      simp [toricRun, toricRunFrom, ToricState.init] at hp
    · intro p hp
      simp [toricRun, toricRunFrom, ToricState.init] at hp
    · intro p hp
      simp [toricRun, toricRunFrom, ToricState.init] at hp
  | succ t ih =>
    rw [run_succ]
    exact boxInv_step x R _ _ ih

end box

/-! ### Parity -/

lemma run_Ex (Ex Ey : Z2 → ZMod 2) : ∀ t, (toricRun 3 Ex Ey t).Ex = Ex := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ]; exact ih

lemma run_Ey (Ex Ey : Z2 → ZMod 2) : ∀ t, (toricRun 3 Ex Ey t).Ey = Ey := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ]; exact ih

lemma sum_shift (f : Z2 → ZMod 2) (B S : Finset Z2) (v : Z2) (hS1 : S ⊆ B)
    (hS2 : ∀ r ∈ S, r - v ∈ B) (hf : ∀ r, f r ≠ 0 → r ∈ S) :
    ∑ r ∈ B, f (r + v) = ∑ r ∈ B, f r := by
  have h1 : ∑ r ∈ B, f (r + v) = ∑ r ∈ B.image (· + v), f r := by
    rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
  have hzero : ∀ T : Finset Z2, S ⊆ T → ∑ r ∈ T, f r = ∑ r ∈ S, f r := by
    intro T hT
    symm
    apply Finset.sum_subset hT
    intro r _ hr
    by_contra hne
    exact hr (hf r hne)
  rw [h1, hzero _ hS1, hzero]
  intro r hr
  rw [Finset.mem_image]
  exact ⟨r - v, hS2 r hr, sub_add_cancel r v⟩

lemma parity (Ex Ey : Finset Z2) (x : Z2) (R : ℕ) (hEx : ∀ y ∈ Ex, z2dist y x ≤ R)
    (hEy : ∀ y ∈ Ey, z2dist y x ≤ R) (t : ℕ) (p : Z2)
    (hp : (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s p = 1) :
    ∃ p', p' ≠ p ∧ (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s p' = 1 := by
  set st := toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t with hst
  have hinv := boxInv_run Ex Ey x R hEx hEy t
  rw [← hst] at hinv
  have hstE : st.Ex = z2Indicator Ex := run_Ex _ _ t
  have hstEy : st.Ey = z2Indicator Ey := run_Ey _ _ t
  set S : Finset Z2 := Finset.Icc (x.1 - R - 1) (x.1 + R) ×ˢ Finset.Icc (x.2 - R - 1) (x.2 + R)
  set B : Finset Z2 := Finset.Icc (x.1 - R - 2) (x.1 + R + 2) ×ˢ
    Finset.Icc (x.2 - R - 2) (x.2 + R + 2)
  have hSB : S ⊆ B := by
    intro r hr
    simp only [S, B, Finset.mem_product, Finset.mem_Icc] at hr ⊢
    omega
  have hinS : ∀ r, InBox x R r → r ∈ S := by
    intro r hr
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    unfold InBox at hr
    omega
  set ux : Z2 → ZMod 2 := fun r => st.Ex r + st.ex r
  set uy : Z2 → ZMod 2 := fun r => st.Ey r + st.ey r
  have hux : ∀ r, ux r ≠ 0 → r ∈ S := by
    intro r hr
    apply hinS
    by_cases h1 : st.Ex r = 0
    · have : st.ex r ≠ 0 := by
        intro h2; apply hr; simp [ux, h1, h2]
      exact hinv.2.2.2 r (Or.inl this)
    · rw [hstE] at h1
      have := hEx _ (mem_of_ind h1)
      unfold z2dist at this
      unfold InBox
      omega
  have huy : ∀ r, uy r ≠ 0 → r ∈ S := by
    intro r hr
    apply hinS
    by_cases h1 : st.Ey r = 0
    · have : st.ey r ≠ 0 := by
        intro h2; apply hr; simp [uy, h1, h2]
      exact hinv.2.2.2 r (Or.inr this)
    · rw [hstEy] at h1
      have := hEy _ (mem_of_ind h1)
      unfold z2dist at this
      unfold InBox
      omega
  have hsum : ∑ r ∈ B, st.s r = 0 := by
    have hs : ∀ r, st.s r = ux r + ux (r + xhat) + uy r + uy (r + yhat) := fun r => by
      simp only [ToricState.s, ux, uy]
    simp only [hs, Finset.sum_add_distrib]
    have e1 : ∑ r ∈ B, ux (r + xhat) = ∑ r ∈ B, ux r := by
      apply sum_shift ux B S xhat hSB _ hux
      intro r hr
      simp only [S, B, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub,
        xhat_fst, xhat_snd] at hr ⊢
      omega
    have e2 : ∑ r ∈ B, uy (r + yhat) = ∑ r ∈ B, uy r := by
      apply sum_shift uy B S yhat hSB _ huy
      intro r hr
      simp only [S, B, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub,
        yhat_fst, yhat_snd] at hr ⊢
      omega
    rw [e1, e2]
    have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by
      rcases z2 a with h | h <;> rw [h] <;> decide
    calc (∑ r ∈ B, ux r) + (∑ r ∈ B, ux r) + (∑ r ∈ B, uy r) + (∑ r ∈ B, uy r)
        = ((∑ r ∈ B, ux r) + (∑ r ∈ B, ux r)) + ((∑ r ∈ B, uy r) + (∑ r ∈ B, uy r)) := by ring
      _ = 0 := by rw [h2, h2, add_zero]
  by_contra hcon
  push Not at hcon
  have hpB : p ∈ B := hSB (hinS p (hinv.1 p (by rw [hp]; decide)))
  rw [Finset.sum_eq_single_of_mem p hpB] at hsum
  · rw [hp] at hsum
    exact absurd hsum (by decide)
  · intro q _ hq
    rcases z2 (st.s q) with h | h
    · exact h
    · exact absurd h (hcon q hq)

/-! ### Backward construction of worldlines -/

/-- the predecessor of a defect at `p` after one step -/
noncomputable def pred (st : ToricState) (clk : ℕ) (p : Z2) : Z2 :=
  if st.stays clk p then p else if st.movesLeft clk (p + xhat) then p + xhat else p + yhat

lemma pred_spec (clk : ℕ) (st : ToricState) (p : Z2) (h : (toricStepClk 3 clk st).s p = 1) :
    st.s (pred st clk p) = 1 ∧ st.survives clk (pred st clk p) ∧
      st.next clk (pred st clk p) = p := by
  rw [step_s] at h
  unfold pred
  by_cases hst : st.stays clk p
  · rw [if_pos hst]
    obtain ⟨hs, hnl, hnd⟩ := hst
    rw [if_neg hnl, if_neg hnd, hs] at h
    refine ⟨hs, Or.inr (Or.inr ⟨⟨hs, hnl, hnd⟩, ?_⟩), ?_⟩
    · by_cases h1 : st.movesLeft clk (p + xhat) <;> by_cases h2 : st.movesDown clk (p + yhat) <;>
        simp only [h1, h2, if_true, if_false] at h <;> simp_all <;> exact absurd h (by decide)
    · simp [ToricState.next, hnl, hnd]
  · rw [if_neg hst]
    -- the parity of the outgoing move at p
    have hout : (st.s p + (if st.movesLeft clk p then 1 else 0) +
        (if st.movesDown clk p then 1 else 0) : ZMod 2) = 0 := by
      by_cases hs : st.s p = 1
      · have : st.movesLeft clk p ∨ st.movesDown clk p := by
          by_contra hc
          push Not at hc
          exact hst ⟨hs, hc.1, hc.2⟩
        rcases this with hl | hd
        · have hnd : ¬ st.movesDown clk p := fun hd => hd.2.2.1 hl
          rw [if_pos hl, if_neg hnd, hs]; decide
        · have hnl : ¬ st.movesLeft clk p := hd.2.2.1
          rw [if_neg hnl, if_pos hd, hs]; decide
      · have hs0 : st.s p = 0 := by rcases z2 (st.s p) with h | h; exact h; exact absurd h hs
        have hnl : ¬ st.movesLeft clk p := fun hl => hs hl.1
        have hnd : ¬ st.movesDown clk p := fun hd => hs hd.1
        rw [if_neg hnl, if_neg hnd, hs0]; ring
    have h' : ((if st.movesLeft clk (p + xhat) then 1 else 0) +
        (if st.movesDown clk (p + yhat) then 1 else 0) : ZMod 2) = 1 := by
      have : (st.s p + (if st.movesLeft clk p then 1 else 0) +
          (if st.movesDown clk p then 1 else 0)) + ((if st.movesLeft clk (p + xhat) then 1 else 0) +
          (if st.movesDown clk (p + yhat) then 1 else 0) : ZMod 2) = 1 := by
        linear_combination h
      rw [hout, zero_add] at this
      exact this
    by_cases hl : st.movesLeft clk (p + xhat)
    · rw [if_pos hl]
      have hnd : ¬ st.movesDown clk (p + yhat) := by
        intro hd
        rw [if_pos hl, if_pos hd] at h'
        exact absurd h' (by decide)
      refine ⟨hl.1, Or.inl ⟨hl, ?_, ?_⟩, ?_⟩
      · rwa [add_sub_cancel_right]
      · rwa [add_sub_cancel_right]
      · simp [ToricState.next, hl]
    · rw [if_neg hl]
      have hd : st.movesDown clk (p + yhat) := by
        by_contra hd
        rw [if_neg hl, if_neg hd] at h'
        exact absurd h' (by decide)
      have hnl' : ¬ st.movesLeft clk (p + yhat) := hd.2.2.1
      refine ⟨hd.1, Or.inr (Or.inl ⟨hd, ?_, ?_⟩), ?_⟩
      · rwa [add_sub_cancel_right]
      · rwa [add_sub_cancel_right]
      · simp [ToricState.next, hnl', hd]

/-- `back E t p k` is the position at time `t - k` of the worldline through `(p, t)` -/
noncomputable def back (Ex Ey : Z2 → ZMod 2) (t : ℕ) (p : Z2) : ℕ → Z2
  | 0 => p
  | k + 1 => pred (toricRun 3 Ex Ey (t - (k + 1))) ((t - (k + 1)) % 3) (back Ex Ey t p k)

lemma back_s (Ex Ey : Z2 → ZMod 2) (t : ℕ) (p : Z2) (hp : (toricRun 3 Ex Ey t).s p = 1) :
    ∀ k, k ≤ t → (toricRun 3 Ex Ey (t - k)).s (back Ex Ey t p k) = 1 := by
  intro k
  induction k with
  | zero => intro _; simpa [back] using hp
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have heq : t - k = (t - (k + 1)) + 1 := by omega
    rw [heq, run_succ] at h
    exact (pred_spec _ _ _ h).1

/-- the worldline ending at the defect `p` at time `t` -/
noncomputable def wl (Ex Ey : Z2 → ZMod 2) (t : ℕ) (p : Z2) : ℕ → Z2 :=
  fun s => back Ex Ey t p (t - s)

lemma wl_is (Ex Ey : Z2 → ZMod 2) (t : ℕ) (p : Z2) (hp : (toricRun 3 Ex Ey t).s p = 1) :
    IsToricWorldline 3 (toricRun 3 Ex Ey) (wl Ex Ey t p) t ∧ wl Ex Ey t p t = p := by
  refine ⟨⟨?_, ?_⟩, by simp [wl, back]⟩
  · have := back_s Ex Ey t p hp t le_rfl
    simpa [wl] using this
  · intro s hs
    have h1 := back_s Ex Ey t p hp (t - (s + 1)) (by omega)
    have heq : t - (t - (s + 1)) = s + 1 := by omega
    rw [heq, run_succ] at h1
    have hspec := pred_spec _ _ _ h1
    have hback : wl Ex Ey t p s = pred (toricRun 3 Ex Ey s) (s % 3) (wl Ex Ey t p (s + 1)) := by
      simp only [wl]
      have h2 : t - s = (t - (s + 1)) + 1 := by omega
      rw [h2, back]
      rw [show t - (t - (s + 1) + 1) = s by omega]
    rw [hback]
    exact ⟨hspec.2.1, hspec.2.2.symm⟩

lemma wl_s' (Ex Ey : Z2 → ZMod 2) (t : ℕ) (p : Z2) (hp : (toricRun 3 Ex Ey t).s p = 1)
    (s : ℕ) (hs : s ≤ t) : (toricRun 3 Ex Ey s).s (wl Ex Ey t p s) = 1 := by
  have := back_s Ex Ey t p hp (t - s) (by omega)
  rwa [show t - (t - s) = s by omega] at this

/-! ### Claim A: a defect above the potential minimum moves -/

lemma claimA (Ex Ey : Finset Z2) (x : Z2) (R : ℕ) (hEx : ∀ y ∈ Ex, z2dist y x ≤ R)
    (hEy : ∀ y ∈ Ey, z2dist y x ≤ R) (τ : ℕ) (hτ : 12 * R + 15 ≤ τ) (hτ3 : τ % 3 = 0)
    (d d' : Z2) (hd : (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s d = 1)
    (hd' : (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s d' = 1)
    (hu : d'.1 + d'.2 < d.1 + d.2) :
    (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).movesLeft 0 d ∨
      (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).movesDown 0 d := by
  set run := toricRun 3 (z2Indicator Ex) (z2Indicator Ey) with hrun
  obtain ⟨hX, hXτ⟩ := wl_is (z2Indicator Ex) (z2Indicator Ey) τ d' hd'
  set X := wl (z2Indicator Ex) (z2Indicator Ey) τ d' with hXdef
  have hbox : ∀ s ≤ τ, InBox x R (X s) := fun s hs =>
    (boxInv_run Ex Ey x R hEx hEy s).1 _ (by rw [wl_s' _ _ τ d' hd' s hs]; decide)
  have hdbox : InBox x R d := (boxInv_run Ex Ey x R hEx hEy τ).1 _ (by rw [hd]; decide)
  by_contra hcon
  push Not at hcon
  obtain ⟨hnl, hnd⟩ := hcon
  have hml : ¬ (run τ).m .c00 (d - xhat) = true ∧ ¬ (run τ).m .c01 (d - xhat) = true := by
    constructor
    · intro h; exact hnl ⟨hd, rfl, Or.inl h⟩
    · intro h; exact hnl ⟨hd, rfl, Or.inr h⟩
  have hmd : ¬ (run τ).m .c00 (d - yhat) = true ∧ ¬ (run τ).m .c10 (d - yhat) = true := by
    constructor
    · intro h; exact hnd ⟨hd, rfl, hnl, Or.inl h⟩
    · intro h; exact hnd ⟨hd, rfl, hnl, Or.inr h⟩
  -- the first time the worldline of `d'` drops below the potential of `d`
  have hex : ∃ t, 1 ≤ t ∧ (X t).1 + (X t).2 + 1 ≤ d.1 + d.2 :=
    ⟨τ, by omega, by rw [hXτ]; omega⟩
  set t0 := Nat.find hex with ht0
  have ht0spec : 1 ≤ t0 ∧ (X t0).1 + (X t0).2 + 1 ≤ d.1 + d.2 := Nat.find_spec hex
  have ht0le : t0 ≤ τ := Nat.find_min' hex ⟨by omega, by rw [hXτ]; omega⟩
  have hfill := lemma_5_7 Ex Ey X τ hX t0 τ ht0spec.1 ht0le le_rfl
  have hρ : 4 * R + 3 ≤ (τ + 1) / 3 := by omega
  have hb0 := hbox t0 ht0le
  unfold InBox at hb0 hdbox
  -- `d` is strictly northeast of `X t0`
  have hne1 : (X t0).1 < d.1 := by
    by_contra hc
    push Not at hc
    apply hmd.2
    apply hfill.2.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold z2dist
      simp only [Prod.fst_sub, Prod.snd_sub, yhat_fst, yhat_snd]
      omega
    · simp only [Prod.fst_sub, Prod.snd_sub, yhat_fst, yhat_snd]
      omega
    · simp only [Set.mem_ofPred_eq, Prod.fst_sub, yhat_fst]
      omega
  have hne2 : (X t0).2 < d.2 := by
    by_contra hc
    push Not at hc
    apply hml.2
    apply hfill.2.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold z2dist
      simp only [Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd]
      omega
    · simp only [Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd]
      omega
    · simp only [Set.mem_ofPred_eq, Prod.snd_sub, xhat_snd]
      omega
  -- hence `t0 = 1`
  have ht01 : t0 = 1 := by
    by_contra hc
    have h2 : 2 ≤ t0 := by have := ht0spec.1; omega
    have hmin := Nat.find_min hex (show t0 - 1 < t0 by omega)
    push Not at hmin
    have hstep := proposition_5_2 _ _ X τ hX (t0 - 1) (by omega)
    rw [show t0 - 1 + 1 = t0 by omega] at hstep
    have h3 := hmin (by omega)
    rcases hstep with h | h | h <;> rw [h] at hne1 hne2 <;>
      (try simp only [Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd, yhat_fst, yhat_snd]
        at hne1 hne2) <;>
      omega
  rw [ht01] at hne1 hne2 hb0
  -- the `m₀₀` cone from `X 1`
  have hpers : ∀ τ', 1 ≤ τ' → τ' ≤ τ →
      (toricRunFrom 3 (ToricState.init (z2Indicator Ex) (z2Indicator Ey)) 0 τ').m .c00 (X 1)
        = true := fun τ' h1 h2 => lemma_5_4 _ _ X τ hX 1 τ' le_rfl h1 h2 .c00
  have hN := (lemma_5_5).1 1 τ (by omega)
  set a := (d.1 - 1 - (X 1).1).toNat
  set b := (d.2 - (X 1).2).toNat
  have hab : a + b ≤ toricGrowthOpp 1 τ := by
    have : ((a + b : ℕ) : ℝ) ≤ 4 * R + 4 := by
      have : a + b ≤ 4 * R + 4 := by omega
      exact_mod_cast this
    have hτr : (12 * R + 15 : ℝ) ≤ τ := by exact_mod_cast hτ
    have : ((a + b : ℕ) : ℝ) ≤ (toricGrowthOpp 1 τ : ℝ) := by
      push_cast at hN this ⊢
      linarith
    exact_mod_cast this
  have hcone := (lemma_5_5).2 (ToricState.init (z2Indicator Ex) (z2Indicator Ey)) 0 (X 1) 1 τ
    .c00 (by omega) (by omega) hpers τ (by omega) le_rfl a b hab
  have hpos : X 1 + ((-1 : ℤ) ^ Chan.c00.i * (a : ℤ), (-1 : ℤ) ^ Chan.c00.j * (b : ℤ)) =
      d - xhat := by
    simp only [Chan.i, Chan.j, pow_zero, one_mul]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, xhat_fst, a]; omega
    · simp only [Prod.snd_add, Prod.snd_sub, xhat_snd, b]; omega
  rw [hpos] at hcone
  exact hml.1 hcone

/-! ### Claim B: defects on a common anti-diagonal move -/

lemma wl_const (Ex Ey : Z2 → ZMod 2) (X : ℕ → Z2) (T : ℕ)
    (hX : IsToricWorldline 3 (toricRun 3 Ex Ey) X T) (s : ℕ) (hs : s < T) (hc : s % 3 ≠ 0) :
    X (s + 1) = X s := by
  rw [(hX.2 s hs).2]
  simp [ToricState.next, no_move_left _ _ hc, no_move_down _ _ hc]

lemma claimB (Ex Ey : Finset Z2) (x : Z2) (R : ℕ) (hEx : ∀ y ∈ Ex, z2dist y x ≤ R)
    (hEy : ∀ y ∈ Ey, z2dist y x ≤ R) (τ : ℕ) (hτ : 12 * R + 15 ≤ τ) (hτ3 : τ % 3 = 0)
    (d d' : Z2) (hd : (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s d = 1)
    (hd' : (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s d' = 1) (hne : d' ≠ d)
    (hu : d'.1 + d'.2 = d.1 + d.2) :
    (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).movesLeft 0 d ∨
      (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).movesDown 0 d := by
  set run := toricRun 3 (z2Indicator Ex) (z2Indicator Ey) with hrun
  obtain ⟨hX, hXτ⟩ := wl_is (z2Indicator Ex) (z2Indicator Ey) τ d' hd'
  set X := wl (z2Indicator Ex) (z2Indicator Ey) τ d' with hXdef
  have hX1 : X (τ - 1) = d' := by
    rw [← hXτ]
    have := wl_const _ _ X τ hX (τ - 1) (by omega) (by omega)
    rw [show τ - 1 + 1 = τ by omega] at this
    exact this.symm
  have hX2 : X (τ - 2) = d' := by
    rw [← hX1]
    have := wl_const _ _ X τ hX (τ - 2) (by omega) (by omega)
    rw [show τ - 2 + 1 = τ - 1 by omega] at this
    exact this.symm
  have hf2 := lemma_5_7 Ex Ey X τ hX (τ - 2) (τ - 2) (by omega) le_rfl (by omega)
  have hf1 := lemma_5_7 Ex Ey X τ hX (τ - 1) (τ - 1) (by omega) le_rfl (by omega)
  rw [hX2] at hf2
  rw [hX1] at hf1
  have hρ2 : 4 * R + 4 ≤ (τ - 2 + 1) / 3 := by omega
  have hρ1 : 4 * R + 4 ≤ (τ - 1 + 1) / 3 := by omega
  have hdbox : InBox x R d := (boxInv_run Ex Ey x R hEx hEy τ).1 _ (by rw [hd]; decide)
  have hd'box : InBox x R d' := (boxInv_run Ex Ey x R hEx hEy τ).1 _ (by rw [hd']; decide)
  unfold InBox at hdbox hd'box
  have hstep1 : run (τ - 1) = toricStepClk 3 1 (run (τ - 2)) := by
    rw [hrun, show τ - 1 = τ - 2 + 1 by omega, run_succ]
    simp only [toricStep]
    congr 1
    omega
  have hstep0 : run τ = toricStepClk 3 2 (run (τ - 1)) := by
    rw [hrun]
    conv_lhs => rw [show τ = τ - 1 + 1 by omega]
    rw [run_succ]
    simp only [toricStep]
    congr 1
    omega
  rcases lt_trichotomy d.1 d'.1 with hlt | heq | hgt
  · -- `d` is northwest of `d'`: an `m₁₀` message grows below `d`
    have hg : ∀ st : ToricState, ∀ ρ : ℕ, 4 * R + 4 ≤ ρ → HalfBallFilled st ρ d' →
        st.m .c10 (d - yhat + xhat) = true := by
      intro st ρ hρ hf
      apply hf.2.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · unfold z2dist
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd,
          yhat_fst, yhat_snd]
        omega
      · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd,
          yhat_fst, yhat_snd]
        omega
      · simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.fst_sub, xhat_fst, yhat_fst]
        omega
    have hm1 : (run (τ - 1)).m .c10 (d - yhat) = true := by
      rw [hstep1]
      apply grow_m 3 1 _ _ _ _ (by norm_num)
      left
      simpa using hg _ _ hρ2 hf2
    have hm0 : (run τ).m .c10 (d - yhat) = true := by
      rw [hstep0]
      apply keep_m 3 2 _ _ _ hm1
      left
      simpa using hg _ _ hρ1 hf1
    by_cases hl : (run τ).movesLeft 0 d
    · exact Or.inl hl
    · exact Or.inr ⟨hd, rfl, hl, Or.inr hm0⟩
  · exfalso
    apply hne
    ext <;> omega
  · -- `d` is southeast of `d'`: an `m₀₁` message grows to the left of `d`
    have hg : ∀ st : ToricState, ∀ ρ : ℕ, 4 * R + 4 ≤ ρ → HalfBallFilled st ρ d' →
        st.m .c01 (d - xhat + yhat) = true := by
      intro st ρ hρ hf
      apply hf.2.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · unfold z2dist
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd,
          yhat_fst, yhat_snd]
        omega
      · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, xhat_fst, xhat_snd,
          yhat_fst, yhat_snd]
        omega
      · simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.snd_sub, xhat_snd, yhat_snd]
        omega
    have hm1 : (run (τ - 1)).m .c01 (d - xhat) = true := by
      rw [hstep1]
      apply grow_m 3 1 _ _ _ _ (by norm_num)
      right
      simpa using hg _ _ hρ2 hf2
    have hm0 : (run τ).m .c01 (d - xhat) = true := by
      rw [hstep0]
      apply keep_m 3 2 _ _ _ hm1
      right
      simpa using hg _ _ hρ1 hf1
    exact Or.inl ⟨hd, rfl, Or.inr hm0⟩

/-! ### Descent of the maximal potential -/

lemma new_defect' (q clk : ℕ) (st : ToricState) (r : Z2) (h : (toricStepClk q clk st).s r ≠ 0) :
    (st.s r ≠ 0 ∧ ¬ st.movesLeft clk r ∧ ¬ st.movesDown clk r) ∨
      st.movesLeft clk (r + xhat) ∨ st.movesDown clk (r + yhat) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  apply h
  rw [step_s, if_neg h1, if_neg h2]
  rcases z2 (st.s r) with hs | hs
  · have hl : ¬ st.movesLeft clk r := fun hm => by rw [hm.1] at hs; exact absurd hs (by decide)
    have hd : ¬ st.movesDown clk r := fun hm => by rw [hm.1] at hs; exact absurd hs (by decide)
    rw [if_neg hl, if_neg hd, hs]; ring
  · by_cases hl : st.movesLeft clk r
    · have hd : ¬ st.movesDown clk r := fun hd => hd.2.2.1 hl
      rw [if_pos hl, if_neg hd, hs]; decide
    · have hd : st.movesDown clk r := h0 (by rw [hs]; decide) hl
      rw [if_neg hl, if_pos hd, hs]; decide

lemma descent (Ex Ey : Finset Z2) (x : Z2) (R : ℕ) (hEx : ∀ y ∈ Ex, z2dist y x ≤ R)
    (hEy : ∀ y ∈ Ey, z2dist y x ≤ R) (τ : ℕ) (hτ : 12 * R + 15 ≤ τ) (hτ3 : τ % 3 = 0) (M : ℤ)
    (hM : ∀ q, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s q ≠ 0 → q.1 + q.2 ≤ M) :
    ∀ p, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) (τ + 1)).s p ≠ 0 → p.1 + p.2 + 1 ≤ M := by
  intro p hp
  rw [run_succ] at hp
  simp only [toricStep, hτ3] at hp
  rcases new_defect' 3 0 _ p hp with ⟨hs, hnl, hnd⟩ | hl | hd
  · have hs1 : (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s p = 1 := by
      rcases z2 ((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s p) with h | h
      · exact absurd h hs
      · exact h
    have hpM := hM p hs
    by_contra hc
    have hpeq : p.1 + p.2 = M := by omega
    have hall : ∀ q, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) τ).s q = 1 →
        q.1 + q.2 = M := by
      intro q hq
      have h1 := hM q (by rw [hq]; decide)
      by_contra hne
      have hlt : q.1 + q.2 < p.1 + p.2 := by omega
      rcases claimA Ex Ey x R hEx hEy τ hτ hτ3 p q hs1 hq hlt with h | h
      · exact hnl h
      · exact hnd h
    obtain ⟨q, hqp, hq⟩ := parity Ex Ey x R hEx hEy τ p hs1
    have hqM := hall q hq
    rcases claimB Ex Ey x R hEx hEy τ hτ hτ3 p q hs1 hq hqp (by omega) with h | h
    · exact hnl h
    · exact hnd h
  · have := hM _ (by rw [hl.1]; decide)
    simp only [Prod.fst_add, Prod.snd_add, xhat_fst, xhat_snd] at this
    omega
  · have := hM _ (by rw [hd.1]; decide)
    simp only [Prod.fst_add, Prod.snd_add, yhat_fst, yhat_snd] at this
    omega

lemma s_const_run (Ex Ey : Z2 → ZMod 2) (t : ℕ) (ht : t % 3 ≠ 0) (p : Z2) :
    (toricRun 3 Ex Ey (t + 1)).s p = (toricRun 3 Ex Ey t).s p := by
  rw [run_succ]
  exact s_const 3 _ _ ht p

lemma iterate (Ex Ey : Finset Z2) (x : Z2) (R : ℕ) (hEx : ∀ y ∈ Ex, z2dist y x ≤ R)
    (hEy : ∀ y ∈ Ey, z2dist y x ≤ R) :
    ∀ k : ℕ, ∀ p, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) (12 * R + 15 + 3 * k)).s p ≠ 0 →
      p.1 + p.2 + k ≤ x.1 + x.2 + 2 * R := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have := (boxInv_run Ex Ey x R hEx hEy _).1 p hp
    unfold InBox at this
    push_cast
    omega
  | succ k ih =>
    intro p hp
    set τ := 12 * R + 15 + 3 * k with hτdef
    have h3 : τ % 3 = 0 := by omega
    have hd := descent Ex Ey x R hEx hEy τ (by omega) h3 (x.1 + x.2 + 2 * R - k)
      (fun q hq => by have := ih q hq; omega)
    have e1 : 12 * R + 15 + 3 * (k + 1) = (τ + 2) + 1 := by omega
    rw [e1, s_const_run _ _ _ (by omega), s_const_run _ _ _ (by omega)] at hp
    have := hd p hp
    push_cast
    omega

theorem main :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Z2) (Ex Ey : Finset Z2),
      (∀ y ∈ Ex, (z2dist y x : ℝ) ≤ r) → (∀ y ∈ Ey, (z2dist y x : ℝ) ≤ r) →
      (∃ t : ℕ, (t : ℝ) ≤ a * r ∧
        ∀ y, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s y = 0) ∧
      ∀ t : ℕ, ∀ y : Z2,
        (((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).ex y ≠ 0 ∨
          (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).ey y ≠ 0) →
            (z2dist y x : ℝ) ≤ a * r) ∧
        ((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s y ≠ 0 →
            (z2dist y x : ℝ) ≤ a * r) := by
  refine ⟨48, by norm_num, ?_⟩
  intro r hr x Ex Ey hEx hEy
  set R : ℕ := ⌊r⌋₊ with hRdef
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using hr)
  have hRr : (R : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hEx' : ∀ y ∈ Ex, z2dist y x ≤ R := fun y hy => Nat.le_floor (hEx y hy)
  have hEy' : ∀ y ∈ Ey, z2dist y x ≤ R := fun y hy => Nat.le_floor (hEy y hy)
  have hdist : ∀ y, InBox x R y → (z2dist y x : ℝ) ≤ 48 * r := by
    intro y hy
    unfold InBox at hy
    have : z2dist y x ≤ 4 * R := by
      unfold z2dist
      omega
    have h' : ((z2dist y x : ℕ) : ℝ) ≤ 4 * R := by exact_mod_cast this
    nlinarith
  refine ⟨⟨12 * R + 15 + 3 * (4 * R + 3), ?_, ?_⟩, ?_⟩
  · push_cast
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    nlinarith
  · intro y
    rcases z2 ((toricRun 3 (z2Indicator Ex) (z2Indicator Ey)
        (12 * R + 15 + 3 * (4 * R + 3))).s y) with h | h
    · exact h
    · exfalso
      have h1 := iterate Ex Ey x R hEx' hEy' (4 * R + 3) y (by rw [h]; decide)
      have h2 := (boxInv_run Ex Ey x R hEx' hEy' _).1 y (by rw [h]; decide)
      unfold InBox at h2
      push_cast at h1
      omega
  · intro t y
    constructor
    · intro hy
      exact hdist y ((boxInv_run Ex Ey x R hEx' hEy' t).2.2.2 y hy)
    · intro hy
      exact hdist y ((boxInv_run Ex Ey x R hEx' hEy' t).1 y hy)

end T58

theorem solution :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Z2) (Ex Ey : Finset Z2),
      (∀ y ∈ Ex, (z2dist y x : ℝ) ≤ r) → (∀ y ∈ Ey, (z2dist y x : ℝ) ≤ r) →
      (∃ t : ℕ, (t : ℝ) ≤ a * r ∧
        ∀ y, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s y = 0) ∧
      ∀ t : ℕ, ∀ y : Z2,
        (((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).ex y ≠ 0 ∨
          (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).ey y ≠ 0) →
            (z2dist y x : ℝ) ≤ a * r) ∧
        ((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s y ≠ 0 →
            (z2dist y x : ℝ) ≤ a * r) :=
  T58.main
