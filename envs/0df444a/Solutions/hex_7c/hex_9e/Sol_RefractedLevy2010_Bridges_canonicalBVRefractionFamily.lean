-- Prove2me | solution 1 for RefractedLevy2010.Bridges.canonicalBVRefractionFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:44:36.905764+00:00
-- url     : https://prove2.me/submissions/3c97502e-de28-4357-b1bd-efd723bb45f2

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_41.hex_35.Thm_RefractedLevy2010_Bridges_canonicalFullPathDriver
import Theorems.hex_3b.hex_58.Thm_RefractedLevy2010_Bridges_measurableDerivativeDrivenFamily
import Theorems.hex_c5.hex_ad.Thm_RefractedLevy2010_Bridges_jointInitialRefractionWithoutCompletion
import Theorems.hex_f7.hex_9e.Thm_RefractedLevy2010_Bridges_bvDriverDerivative
import Theorems.hex_95.hex_00.Thm_RefractedLevy2010_Bridges_shiftedNegativePath

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) :
    ∃ (S : Set (ℝ≥0 → ℝ)) (Q : Measure S) (J : Ω → S)
      (V : ℝ → ℝ≥0 → S → ℝ),
      Measurable J ∧ Q = P.map J ∧
      (∀ ω t, (J ω).1 t = X.X t ω) ∧
      (∀ ω s, (fun t : ℝ≥0 => X.X (s+t) ω-X.X s ω) ∈ S) ∧
      Measurable (fun p : ℝ × ℝ≥0 × S => V p.1 p.2.1 p.2.2) ∧
      (∀ᵐ i ∂Q, ∀ (y : ℝ) (t : ℝ≥0), V y t i = y+i.1 t -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal i then (1 : ℝ) else 0)) := by
  let S : Set (ℝ≥0 → ℝ) := {z | z 0 = 0 ∧
    (∀ t, ContinuousWithinAt z (Ici t) t) ∧
    (∀ t > 0, ∃ l, Tendsto z (𝓝[<] t) (𝓝 l)) ∧
    ∀ t l, 0 < t → Tendsto z (𝓝[<] t) (𝓝 l) → z t ≤ l}
  have hS (ω : Ω) : (fun t => X.X t ω) ∈ S :=
    ⟨X.X_zero ω,X.rightCont ω,X.leftLim ω,X.noPosJumps ω⟩
  obtain ⟨Q,G,Y,hψ,hd,hVar,hEval,J,hJ,hQ,hCopy⟩ :=
    Bridges.canonicalFullPathDriver X S hS (fun _ h => h.1) (fun _ h => h.2.1)
      (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
  have hBY : Y.BoundedVariation := hVar.2 hBV
  have hyD : δ < Y.drift := hd.symm ▸ hδ.2 hBV
  have hD := Bridges.bvDriverDerivative Y hBY
  have hR (q : ℚ) := Bridges.measurableDerivativeDrivenFamily Y δ b (q : ℝ) Y.drift hδ.1.le hyD hD
  obtain ⟨V,hVm,hV⟩ := Bridges.jointInitialRefractionWithoutCompletion Y δ b hδ.1.le hR
  refine ⟨S,Q,J,V,hJ,hQ,?_,fun ω s => Bridges.shiftedNegativePath X s ω,hVm,?_⟩
  · intro ω t
    exact (hEval t (J ω)).symm.trans (hCopy t ω)
  · simpa only [hEval] using hV
