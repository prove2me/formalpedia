-- Prove2me | solution 1 for Kyprianou.Ch09.Games.gameValueFromBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:33.820957+00:00
-- url     : https://prove2.me/submissions/ec8c17e6-bfaf-46a7-a07d-4acbb7e18698

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

open MeasureTheory Set
open Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Once the two single-opponent expectation bounds are established,
the exact lower Dynkin value and the saddle inequalities follow by order. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (G H : ℝ → ℝ) (q x v : ℝ)
    (terminalG terminalH : Ω → ℝ) (τs σs : Ω → WithTop ℝ≥0)
    (hτ : AdmissibleStop F τs) (hσ : AdmissibleStop F σs)
    (hV : 0 ≤ v)
    (hUpper : ∀ τ, AdmissibleStop F τ →
      (∫ w, gameGain X G H q x terminalG terminalH τ σs w ∂P) ≤ v)
    (hLower : ∀ σ, AdmissibleStop F σ →
      v ≤ (∫ w, gameGain X G H q x terminalG terminalH τs σ w ∂P)) :
    genericGameValue P F X G H q x terminalG terminalH = v ∧
      (∀ τ σ : Ω → WithTop ℝ≥0,
        AdmissibleStop F τ → AdmissibleStop F σ →
        (∫ w, gameGain X G H q x terminalG terminalH τ σs w ∂P) ≤
        (∫ w, gameGain X G H q x terminalG terminalH τs σs w ∂P) ∧
        (∫ w, gameGain X G H q x terminalG terminalH τs σs w ∂P) ≤
        (∫ w, gameGain X G H q x terminalG terminalH τs σ w ∂P)) := by
  let B := fun τ : Ω → WithTop ℝ≥0 =>
    {b : ℝ | ∃ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ ∧
      b = ∫ w, gameGain X G H q x terminalG terminalH τ σ w ∂P}
  have hMem (τ : Ω → WithTop ℝ≥0) :
      (∫ w, gameGain X G H q x terminalG terminalH τ σs w ∂P) ∈ B τ :=
    ⟨σs, hσ, rfl⟩
  have hUB (τ : Ω → WithTop ℝ≥0) (h : AdmissibleStop F τ) :
      sInf (B τ) ≤ v := by
    by_cases hb : BddBelow (B τ)
    · exact (csInf_le hb (hMem τ)).trans (hUpper τ h)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact hV
  have hLB : v ≤ sInf (B τs) := by
    refine le_csInf ⟨_, hMem τs⟩ ?_
    rintro r ⟨σ, h, rfl⟩
    exact hLower σ h
  have he : (∫ w, gameGain X G H q x terminalG terminalH τs σs w ∂P) = v :=
    le_antisymm (hUpper τs hτ) (hLower σs hσ)
  refine ⟨?_, fun τ σ h1 h2 => ?_⟩
  · change sSup {a : ℝ | ∃ τ : Ω → WithTop ℝ≥0, AdmissibleStop F τ ∧ a = sInf (B τ)} = v
    let A := {a : ℝ | ∃ τ : Ω → WithTop ℝ≥0, AdmissibleStop F τ ∧ a = sInf (B τ)}
    have hA : sInf (B τs) ∈ A := ⟨τs, hτ, rfl⟩
    have hAbove : ∀ a ∈ A, a ≤ v := by
      rintro a ⟨τ, h, rfl⟩
      exact hUB τ h
    exact le_antisymm (csSup_le ⟨_, hA⟩ hAbove) (hLB.trans (le_csSup ⟨v, hAbove⟩ hA))
  · simp only [he]
    exact ⟨hUpper τ h1, hLower σ h2⟩
