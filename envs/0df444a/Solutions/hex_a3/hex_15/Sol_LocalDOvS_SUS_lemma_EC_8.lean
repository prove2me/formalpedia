-- Prove2me | solution 1 for LocalDOvS.SUS.lemma_EC_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:57:26.540473+00:00
-- url     : https://prove2.me/submissions/661e24f5-cbf9-4b03-a097-b07eac29c198

import Mathlib
import Definitions.hex_31.hex_1b.Def_LocalDOvS_SUS_susState__311ba0

open scoped NNReal
open LocalDOvS.SUS

def susInv (st : SUSState) : Prop :=
  ((st.x0 : ℤ) - st.s ≤ st.xL ∧ (st.xL : ℤ) ≤ st.x0) ∧
    ((st.x0 : ℤ) + ((st.M : ℤ) - 1) * st.s ≤ st.xU ∧
      (st.xU : ℤ) ≤ st.x0 + ((st.M : ℤ) - 1) * st.s + st.s)

set_option maxHeartbeats 1000000 in
theorem susInv_typeI (st : SUSState) (hinv : susInv st) (j l : ℕ) (hj : j < st.M)
    (hl : l < st.M) (hjl : j ≠ l) : susInv (typeIUpdate st j l) := by
  unfold typeIUpdate
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hinv
  split_ifs with h
  · refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> simp only <;> push_cast <;> nlinarith
  · have hlj : l < j := by omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only
    · push_cast; nlinarith
    · push_cast; nlinarith
    · push_cast [Nat.cast_sub (by omega : l + 1 ≤ st.M)]; nlinarith
    · push_cast [Nat.cast_sub (by omega : l + 1 ≤ st.M)]
      have : ((st.M:ℤ) - 1) * st.s + st.s = st.M * st.s := by ring
      nlinarith

set_option maxHeartbeats 1000000 in
theorem susInv_typeII (st : SUSState) (hinv : susInv st) (hM : 1 ≤ st.M) :
    susInv (typeIIUpdate st) := by
  unfold typeIIUpdate
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hinv
  have hs0 : (0:ℤ) ≤ st.s := by positivity
  have hq1 : 2 * ((st.M + 1) / 2) ≤ st.M + 1 := Nat.mul_div_le _ _
  have hq2 : st.M ≤ 2 * ((st.M + 1) / 2) := by omega
  have hq1' : (2:ℤ) * (((st.M + 1) / 2 : ℕ) : ℤ) ≤ st.M + 1 := by exact_mod_cast hq1
  have hq2' : (st.M : ℤ) ≤ 2 * (((st.M + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hq2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> push_cast
  · nlinarith
  · exact h2
  · nlinarith [mul_le_mul_of_nonneg_right hq1' hs0]
  · nlinarith [mul_le_mul_of_nonneg_right hq2' hs0]

theorem susInv_look (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (D : ℕ → ℕ → ℝ) (st : SUSState)
    (hinv : susInv st) (hM : 3 ≤ st.M) : susInv (lookStep N σ ε δ pick D st) := by
  unfold lookStep
  dsimp only
  split_ifs with hI hv
  · obtain ⟨h1, h2, h3, _⟩ := hv
    refine susInv_typeI _ ?_ _ _ h1 h2 h3
    exact hinv
  · have hc := Classical.choose_spec hI
    obtain ⟨h1, h2, h3, _⟩ := hc
    refine susInv_typeI _ ?_ _ _ h1 h2 h3
    exact hinv
  · exact susInv_typeII _ hinv (by simp only; omega)

theorem susInv_go (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (h : List (ℕ × ℝ)) : ∀ fuel st, susInv st → susInv (susGo N σ ε δ pick tie h fuel st).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hst
    unfold susGo
    split <;> exact hst
  | succ n ih =>
    intro st hst
    unfold susGo
    split_ifs with hM
    · split
      · exact hst
      · exact ih _ (susInv_look _ _ _ _ _ _ _ hst hM)
    · split <;> exact hst

theorem solution (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (h : List (ℕ × ℝ)) :
    let st := susState N σ ε δ pick tie h
    ((st.x0 : ℤ) - st.s ≤ st.xL ∧ (st.xL : ℤ) ≤ st.x0) ∧
    ((st.x0 : ℤ) + ((st.M : ℤ) - 1) * st.s ≤ st.xU ∧
      (st.xU : ℤ) ≤ st.x0 + ((st.M : ℤ) - 1) * st.s + st.s) := by
  intro st
  have : susInv st := by
    apply susInv_go
    simp only [susInv, initState]
    push_cast
    refine ⟨⟨trivial, trivial⟩, by linarith, by linarith⟩
  exact this
