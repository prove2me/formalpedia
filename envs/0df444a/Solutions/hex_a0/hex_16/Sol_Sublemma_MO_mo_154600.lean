-- Prove2me | solution 1 for Sublemma.MO.mo_154600
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:46:18.69175+00:00
-- url     : https://prove2.me/submissions/85ff89dd-114a-4ac9-b05c-514efb43aa31

import Mathlib
import Definitions.hex_e0.hex_0c.Def_Sublemma_Rem_mo_154600

set_option autoImplicit false
open Problem

/-- The all-`true` word. -/
def w1 : ℕ → Bool := fun _ => true

/-- The word that is `true` everywhere except for a single `false` at position `k`. -/
def w2 (k : ℕ) : ℕ → Bool := fun n => if n = k then false else true

lemma w2_of_ne {k n : ℕ} (h : n ≠ k) : w2 k n = true := by simp [w2, h]

lemma w2_self (k : ℕ) : w2 k k = false := by simp [w2]

lemma words_ne (k : ℕ) : w1 ≠ w2 k := by
  intro h
  have : w1 k = w2 k k := by rw [h]
  rw [w2_self, w1] at this
  exact Bool.noConfusion this

/-- Both words have exactly the all-`true` block as their set of infinitely recurring factors. -/
lemma infFactors_w1 (k : ℕ) : InfFactors k w1 = {w | ∀ j, w j = true} := by
  ext w
  constructor
  · intro hw j
    obtain ⟨p, -, hp⟩ := hw 0
    exact (hp j).symm
  · intro hw N
    exact ⟨N, le_refl N, fun j => (hw j).symm⟩

lemma infFactors_w2 (k : ℕ) : InfFactors k (w2 k) = {w | ∀ j, w j = true} := by
  ext w
  constructor
  · intro hw j
    obtain ⟨p, hpN, hp⟩ := hw (k + 1)
    have : w2 k (p + j) = true := w2_of_ne (by omega)
    rw [hp j] at this
    exact this
  · intro hw N
    refine ⟨max N (k + 1), le_max_left _ _, fun j => ?_⟩
    have : w2 k (max N (k + 1) + j) = true := by
      refine w2_of_ne ?_
      have := le_max_right N (k + 1)
      omega
    rw [this, hw j]

lemma simInf_words (k : ℕ) : SimInf k w1 (w2 k) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [w1, w2_of_ne (by omega)]
  · rw [infFactors_w1, infFactors_w2]

/-- The two-state automaton "the word contains no `false`": state `0` loops on `true` and
is accepting, a `false` sends it to the rejecting sink `1`. -/
def A2 : BuchiAutomaton Bool 2 where
  init := {0}
  trans := fun q x => if x = true then {q} else {1}
  acc := {0}

lemma accepts_w1 : Accepts A2 w1 := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · simp [A2]
  · intro n; simp [A2, w1]
  · intro N; exact ⟨N, le_refl N, by simp [A2]⟩

lemma not_accepts_w2 (k : ℕ) : ¬ Accepts A2 (w2 k) := by
  rintro ⟨ρ, ⟨-, hstep⟩, hacc⟩
  -- the `false` at position `k` drives the run into the sink, forever
  have hk1 : ρ (k + 1) = 1 := by
    have := hstep k
    rw [w2_self] at this
    simpa [A2] using this
  have sink : ∀ n, k + 1 ≤ n → ρ n = 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hk1
    | succ m _ ih =>
        have h := hstep m
        rw [ih] at h
        rcases Bool.eq_false_or_eq_true (w2 k m) with hb | hb <;>
          rw [hb] at h <;> simpa [A2] using h
  obtain ⟨n, hn, hmem⟩ := hacc (k + 1)
  rw [sink n hn] at hmem
  simp [A2] at hmem

lemma separates_A2 (k : ℕ) : Separates A2 w1 (w2 k) :=
  Or.inl ⟨accepts_w1, not_accepts_w2 k⟩

/-- **Disproof of `Sublemma.MO.mo_154600`.** Taking the alphabet `Bool` and `c = 2`: for every
`k`, the all-`true` word and the word with a single `false` at position `k` are distinct and
`∼_k^∞`-equivalent, yet the two-state automaton `A2` separates them. So no `k` makes every
separating automaton have more than `2` states. -/
theorem solution : ¬ (∀ (X : Type) [Fintype X], ∀ c : ℕ, ∃ k : ℕ, ∀ ξ η : ℕ → X,
    ξ ≠ η → SimInf k ξ η →
      ∀ (s : ℕ) (A : BuchiAutomaton X s), Separates A ξ η → c < s) := by
  intro h
  obtain ⟨k, hk⟩ := h Bool 2
  have hlt : (2 : ℕ) < 2 := hk w1 (w2 k) (words_ne k) (simInf_words k) 2 A2 (separates_A2 k)
  exact absurd hlt (lt_irrefl 2)
