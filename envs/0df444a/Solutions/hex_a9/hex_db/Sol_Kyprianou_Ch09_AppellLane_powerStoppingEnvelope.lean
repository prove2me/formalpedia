-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.powerStoppingEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:25:02.62845+00:00
-- url     : https://prove2.me/submissions/b746e19c-0a9e-4b57-a640-d36986c2adcf

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

/-- A first-weak-passage power identity and a universal upper bound give
actual attainment of the stopping supremum; no selection witness is used. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (n : ℕ) (Q : Polynomial ℝ) (q z x : ℝ) (hz : 0 ≤ z)
    (hCad : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    let τ := firstWeakAbove (fun t w => x + X t w) z
    let V := appellCandidateValue P ν X e Q z x
    AdmissibleStop F τ →
    (∀ σ, AdmissibleStop F σ →
      (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) σ w ∂P) ≤ V) →
    ((∫ w, match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) * (x + X t w)^n ∂P) = V) →
    AdmissibleStop F τ ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) = V ∧
      optionValue P F X (powerGain n) q x (fun _ => 0) =
        (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) := by
  intro τ V hτ hUpper hHit
  have hEq : (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) = V := by
    rw [← hHit]
    apply integral_congr_ae
    filter_upwards [hCad] with w hw
    dsimp only [stoppedGain]
    induction h : τ w using WithTop.recTopCoe with
    | top => rfl
    | coe t =>
      have hContact := Kyprianou.Ch09.AppellLane.finiteWeakContact
        (fun s => x + X s w) z t (continuousWithinAt_const.add (hw t)) h
      simp only [powerGain, max_eq_left (hz.trans hContact)]
  have hValue : optionValue P F X (powerGain n) q x (fun _ => 0) = V := by
    unfold optionValue
    let A := {y : ℝ | ∃ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ ∧
      y = ∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) σ w ∂P}
    change sSup A = V
    have hmem : V ∈ A := ⟨τ,hτ,hEq.symm⟩
    apply le_antisymm
    · apply csSup_le ⟨V,hmem⟩
      rintro _ ⟨σ,hσ,rfl⟩
      exact hUpper σ hσ
    · exact le_csSup ⟨V,by rintro _ ⟨σ,hσ,rfl⟩; exact hUpper σ hσ⟩
        hmem
  exact ⟨hτ,hValue,hValue.trans hEq.symm⟩
