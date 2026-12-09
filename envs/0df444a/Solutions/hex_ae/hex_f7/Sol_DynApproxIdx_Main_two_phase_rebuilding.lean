-- Prove2me | solution 1 for DynApproxIdx.Main.two_phase_rebuilding
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:06:48.538714+00:00
-- url     : https://prove2.me/submissions/47e0726c-c68d-4ed2-a989-77a5c04d7322
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_50.hex_db.Thm_DynApproxIdx_Main_phase_replay_simulation

open DynApproxIdx.Main MeasureTheory

private theorem before_operation (k : ℕ) (σ : List Op) (j : ℕ) :
    nAt k σ j = prefixSize k σ (j - 1) := by
  cases j <;> simp [nAt, prefixSize, textAt]

private theorem replay_bounds {k d w i : ℕ} {σ : List Op} (hk : 1 ≤ k)
    (X : PhaseReplay k σ d w i) :
    let s := prefixSize k σ X.start
    RestrictedSeq k s X.history ∧ 2 ^ k ≤ s ∧ 4 * prefixSize k σ i ≤ 9 * s ∧
      s ≤ 2 * prefixSize k σ i :=
  phase_history_bounds k hk σ X.history X.start X.pivot i X.schedule X.activeFrom X.activeUntil

private theorem bad_replay_measure {c K b : ℝ} {e k d w i : ℕ} {σ : List Op}
    {R : DynBrooks.Program} (hk : 1 ≤ k) (hR : RestrictedIndex c e b R K d)
    (X : PhaseReplay k σ d w i) :
    let s := prefixSize k σ X.start
    DynBrooks.coinMeasure w {ω | ¬ phaseWithin c e K R k s X.history (X.tape ω)} ≤
      ENNReal.ofReal ((s : ℝ) ^ (-b)) := by
  let s := prefixSize k σ X.start
  let E := {η : ℕ → BitVec X.bits | ¬ phaseWithin c e K R k s X.history η}
  have localBound : DynBrooks.coinMeasure X.bits E ≤ ENNReal.ofReal ((s : ℝ) ^ (-b)) :=
    (hR.2 k hk s X.history (replay_bounds hk X).1 X.bits X.width).2.2.2
  exact (X.law.measure_preimage_le E).trans localBound

theorem solution (c₀ : ℝ) (e₀ : ℕ) (hc₀ : 1 < c₀)
    (hfixed : ∀ b : ℝ, 0 < b →
      ∃ (R : DynBrooks.Program) (K : ℝ) (d : ℕ), RestrictedIndex c₀ e₀ b R K d) :
    ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ b : ℝ, 0 < b →
      ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
        ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w : ℕ, cw * widthReq k σ ≤ w →
          (∀ ω : ℕ → BitVec w, QueriesCorrect P ω k σ) ∧
          ∀ j : ℕ, j ≤ σ.length →
            let phaseScale := fun u : ℕ =>
              2 ^ k ≤ u ∧ 4 * nAt k σ j ≤ 9 * u ∧ u ≤ 2 * nAt k σ j
            ∃ (s t : ℕ) (A B : Set (ℕ → BitVec w)),
              phaseScale s ∧ phaseScale t ∧
              {ω | ¬ OpWithin c e C P ω k σ j} ⊆ A ∪ B ∧
              DynBrooks.coinMeasure w A ≤ ENNReal.ofReal ((s : ℝ) ^ (-b)) ∧
              DynBrooks.coinMeasure w B ≤ ENNReal.ofReal ((t : ℝ) ^ (-b)) := by
  obtain ⟨c, hc, e, hsim⟩ := phase_replay_simulation c₀ e₀ hc₀
  refine ⟨c, hc, e, ?_⟩
  intro b hb
  obtain ⟨R, K, d, hR⟩ := hfixed b hb
  obtain ⟨P, C, cw, hP⟩ := hsim b K d R hb hR
  refine ⟨P, C, cw, ?_⟩
  intro k hk σ hvalid w hw
  have hreplay := hP k hk σ hvalid w hw
  constructor
  · intro ω i κ pat out hop hout
    have hi := (List.getElem?_eq_some_iff.mp hop).1
    obtain ⟨X, _, forward, _⟩ := hreplay (i+1) hi
    obtain ⟨p, hp, htext, houtput⟩ := forward i κ pat out ω rfl hop hout
    have hrestricted := (replay_bounds hk X).1
    have hcorrect := (hR.2 k hk _ X.history hrestricted X.bits X.width).1
    rw [← htext]
    exact hcorrect (X.tape ω) p κ pat out hp houtput
  · intro j hj
    obtain ⟨X, Y, _, hrun⟩ := hreplay j hj
    let s := prefixSize k σ X.start
    let t := prefixSize k σ Y.start
    let A := {ω | ¬ phaseWithin c₀ e₀ K R k s X.history (X.tape ω)}
    let B := {ω | ¬ phaseWithin c₀ e₀ K R k t Y.history (Y.tape ω)}
    let N := {ω : ℕ → BitVec w |
      ¬ (phaseWithin c₀ e₀ K R k s X.history (X.tape ω) →
         phaseWithin c₀ e₀ K R k t Y.history (Y.tape ω) → OpWithin c e C P ω k σ j)}
    have hnull : DynBrooks.coinMeasure w N = 0 := ae_iff.mp hrun
    have scale (Z : PhaseReplay k σ d w (j-1)) :
        2 ^ k ≤ prefixSize k σ Z.start ∧
        4 * nAt k σ j ≤ 9 * prefixSize k σ Z.start ∧ prefixSize k σ Z.start ≤ 2 * nAt k σ j := by
      rw [before_operation]
      exact (replay_bounds hk Z).2
    refine ⟨s, t, A ∪ N, B, scale X, scale Y, ?_, ?_, bad_replay_measure hk hR Y⟩
    · intro ω hbad
      by_contra outside
      have hgoodX : phaseWithin c₀ e₀ K R k s X.history (X.tape ω) := by
        by_contra hx
        exact outside (Or.inl (Or.inl hx))
      have hgoodY : phaseWithin c₀ e₀ K R k t Y.history (Y.tape ω) := by
        by_contra hy
        exact outside (Or.inr hy)
      exact outside (Or.inl (Or.inr (fun run => hbad (run hgoodX hgoodY))))
    · calc
        _ ≤ DynBrooks.coinMeasure w A + DynBrooks.coinMeasure w N := measure_union_le _ _
        _ = DynBrooks.coinMeasure w A := by rw [hnull, add_zero]
        _ ≤ _ := bad_replay_measure hk hR X
