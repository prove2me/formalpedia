-- Prove2me | solution 1 for ReferencePricing.Myopic.myopicPricePath_monotone
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:22:57.204256+00:00
-- url     : https://prove2.me/submissions/65ff1e68-2ed0-47cf-982d-02b70bbd360a

import Mathlib
import Definitions.hex_23.hex_86.Def_ReferencePricing_Myopic_Assumptions
import Definitions.hex_fc.hex_93.Def_ReferencePricing_Myopic_myopicPrice
import Theorems.hex_1e.hex_bb.Thm_ReferencePricing_Myopic_lemma1_myopicPrice_monotone

open ReferencePricing.Myopic

lemma refpricing_myopicPrice_mem (prof : ℝ → ℝ → ℝ) (pbar r : ℝ) (hpbar : 0 ≤ pbar) :
    myopicPrice prof pbar r ∈ Set.Icc (0 : ℝ) pbar := by
  unfold myopicPrice
  set S := {p | p ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar, prof p' r ≤ prof p r}
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty]; exact ⟨le_rfl, hpbar⟩
  · have hb : BddAbove S := ⟨pbar, fun p hp => hp.1.2⟩
    obtain ⟨q, hq⟩ := h
    exact ⟨le_trans hq.1.1 (le_csSup hb hq), csSup_le ⟨q, hq⟩ fun p hp => hp.1.2⟩

lemma refpricing_myopicState_mem (prof : ℝ → ℝ → ℝ) (α pbar r₀ : ℝ) (hpbar : 0 ≤ pbar)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) pbar) (t : ℕ) :
    myopicState prof α pbar r₀ t ∈ Set.Icc (0 : ℝ) pbar := by
  induction t with
  | zero => exact hr₀
  | succ t ih =>
    have hp := refpricing_myopicPrice_mem prof pbar (myopicState prof α pbar r₀ t) hpbar
    simp only [myopicState]
    constructor <;> nlinarith [ih.1, ih.2, hp.1, hp.2]

theorem solution (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (α pbar : ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hR0 : ∀ r, R 0 r = 0) (hd : Differentiable ℝ d)
    (hA1 : Assumption1 d R pbar) (hA2 : Assumption2 R) (hA3 : Assumption3 d R pbar) :
    ∀ r₀ ∈ Set.Icc (0 : ℝ) pbar,
      (r₀ ≤ myopicPrice (profit d R) pbar r₀ → Monotone (myopicPricePath (profit d R) α pbar r₀)) ∧
        (myopicPrice (profit d R) pbar r₀ ≤ r₀ →
          Antitone (myopicPricePath (profit d R) α pbar r₀)) := by
  intro r₀ hr₀
  have hmono := lemma1_myopicPrice_monotone d R pbar hpbar hR0 hd hA1 hA2 hA3
  set f := myopicPrice (profit d R) pbar with hf
  set r := myopicState (profit d R) α pbar r₀ with hr
  have hmem : ∀ t, r t ∈ Set.Icc (0 : ℝ) pbar :=
    refpricing_myopicState_mem _ α pbar r₀ hpbar.le hα₀ hα₁ hr₀
  have hsucc : ∀ t, r (t + 1) = α * r t + (1 - α) * f (r t) := fun t => rfl
  constructor
  · intro h0
    have key : ∀ t, r t ≤ f (r t) ∧ r t ≤ r (t + 1) ∧ f (r t) ≤ f (r (t + 1)) := by
      intro t
      induction t with
      | zero =>
        have h0' : r 0 ≤ f (r 0) := h0
        have h1 : r 0 ≤ r 1 := by rw [hsucc 0]; nlinarith
        exact ⟨h0', h1, hmono (hmem 0) (hmem 1) h1⟩
      | succ t ih =>
        obtain ⟨a, _, c⟩ := ih
        have a' : r (t + 1) ≤ f (r (t + 1)) := by
          have : r (t + 1) ≤ f (r t) := by rw [hsucc t]; nlinarith
          linarith
        have b' : r (t + 1) ≤ r (t + 2) := by rw [hsucc (t + 1)]; nlinarith
        exact ⟨a', b', hmono (hmem _) (hmem _) b'⟩
    exact monotone_nat_of_le_succ fun t => (key t).2.2
  · intro h0
    have key : ∀ t, f (r t) ≤ r t ∧ r (t + 1) ≤ r t ∧ f (r (t + 1)) ≤ f (r t) := by
      intro t
      induction t with
      | zero =>
        have h0' : f (r 0) ≤ r 0 := h0
        have h1 : r 1 ≤ r 0 := by rw [hsucc 0]; nlinarith
        exact ⟨h0', h1, hmono (hmem 1) (hmem 0) h1⟩
      | succ t ih =>
        obtain ⟨a, _, c⟩ := ih
        have a' : f (r (t + 1)) ≤ r (t + 1) := by
          have : f (r t) ≤ r (t + 1) := by rw [hsucc t]; nlinarith
          linarith
        have b' : r (t + 2) ≤ r (t + 1) := by rw [hsucc (t + 1)]; nlinarith
        exact ⟨a', b', hmono (hmem _) (hmem _) b'⟩
    exact antitone_nat_of_succ_le fun t => (key t).2.2
