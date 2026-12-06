-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.stoppingEnvelopeAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:44:36.420572+00:00
-- url     : https://prove2.me/submissions/b883f743-4765-45af-8dd2-5a4ecb56c843

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- An integrable excessive majorant whose candidate threshold attains
contact gives the source option value, with no finiteness imposed on
the allowed stopping times. The stopped value at infinity is zero. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (G V : ℝ → ℝ) (q x : ℝ)
    (hMajor : ∀ z : ℝ, G z ≤ V z)
    (hIntG : ∀ τ, Kyprianou.Ch09.B1.AdmissibleStop F τ →
      Integrable (Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τ) P)
    (hIntV : ∀ τ, Kyprianou.Ch09.B1.AdmissibleStop F τ →
      Integrable (Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τ) P)
    (hUpper : ∀ τ, Kyprianou.Ch09.B1.AdmissibleStop F τ →
      (∫ ω, Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τ ω ∂P) ≤ V x)
    (τstar : Ω → WithTop ℝ≥0) (hst : Kyprianou.Ch09.B1.AdmissibleStop F τstar)
    (hContact : Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τstar =ᵐ[P]
      Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τstar)
    (hExact : (∫ ω, Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τstar ω ∂P) = V x) :
    Kyprianou.Ch09.B1.optionValue P F X G q x (fun _ => 0) = V x ∧
    Kyprianou.Ch09.B1.optionValue P F X G q x (fun _ => 0) =
      ∫ ω, Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τstar ω ∂P := by
  let f := fun τ => Kyprianou.Ch09.B1.stoppedGain X G q x (fun _ => 0) τ
  let g := fun τ => Kyprianou.Ch09.B1.stoppedGain X V q x (fun _ => 0) τ
  let A := {z : ℝ | ∃ τ : Ω → WithTop ℝ≥0, Kyprianou.Ch09.B1.AdmissibleStop F τ ∧
    z = ∫ ω, f τ ω ∂P}
  have hfg (τ : Ω → WithTop ℝ≥0) (ω : Ω) : f τ ω ≤ g τ ω := by
    dsimp [f,g,Kyprianou.Ch09.B1.stoppedGain]
    induction τ ω using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe t => exact mul_le_mul_of_nonneg_left (hMajor _) (Real.exp_nonneg _)
  have hUp : ∀ z ∈ A, z ≤ V x := by
    rintro z ⟨τ,hτ,rfl⟩
    exact (integral_mono (hIntG τ hτ) (hIntV τ hτ) (hfg τ)).trans (hUpper τ hτ)
  have hTouch : (∫ ω, f τstar ω ∂P) = V x :=
    (integral_congr_ae hContact).trans hExact
  have hMem : V x ∈ A := ⟨τstar,hst,hTouch.symm⟩
  have hVal : sSup A = V x := le_antisymm (csSup_le ⟨_,hMem⟩ hUp)
    (le_csSup ⟨V x,hUp⟩ hMem)
  change sSup A = V x ∧ sSup A = _
  rw [hTouch]
  exact ⟨hVal,hVal⟩
