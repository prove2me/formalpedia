-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rootTiltScalesAndTails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:23:26.593782+00:00
-- url     : https://prove2.me/submissions/9fff50a4-bbb0-4bc4-aaeb-285ba4872b01

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_fd.hex_49.Thm_RefractedLevy2010_Bridges_tiltedScaleMonotone
import Theorems.hex_62.hex_a1.Thm_RefractedLevy2010_Bridges_tiltedScalePositiveLimit
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_f0.hex_58.Thm_RefractedLevy2010_Bridges_positiveScaleDerivativeTail
import Theorems.hex_4a.hex_f4.Thm_RefractedLevy2010_Bridges_positiveDiscountScaleUnbounded

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r) :
    0 < p ∧ p < r ∧
    Monotone (fun x => Real.exp (-p*x)*W x) ∧
    Monotone (fun x => Real.exp (-r*x)*V x) ∧
    IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0) ∧
    0 < tailLaplace (deriv W) r b ∧
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 C) ∧
      Tendsto (fun x : ℝ => Real.exp (-r*x)*V x) atTop (𝓝 D) := by
  obtain ⟨hd,hd',hpr⟩ := Bridges.scalePairRootDomains X δ q hδ hq.le
  have hp' : Phi X.ψ q = p := hp.csSup_eq
  have hr' : Phi (fun θ => X.ψ θ-δ*θ) q = r := hr.csSup_eq
  have hR := hpr hq
  rw [hp',hr'] at hR
  have hr0 := hR.1.trans hR.2
  have hTail (θ : ℝ) (hθ : p < θ) : q < X.ψ θ :=
    (hd.2 θ (hR.1.le.trans hθ.le)).1 (hp'.symm ▸ hθ)
  have hXI : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,hdrift⟩ := Bridges.subtractDeterministicDrift X δ
  have hYI : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hBV : X.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hd : 0 < Y.drift := by rw [hdrift]; exact sub_pos.mpr (hδ.2 hBV)
    exact hd.not_ge H.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hrY : IsRoot Y.ψ q r := by
    have hE : Y.ψ = fun θ => X.ψ θ-δ*θ := funext hψ
    rw [hE]; exact hr
  have hMW := Bridges.tiltedScaleMonotone X hXI q hq.le p hp W hW
  have hMV := Bridges.tiltedScaleMonotone Y hYI q hq.le r hrY V hVY
  have hWI : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr0.le (hTail r hR.2)).1
  have hD0 := (Bridges.scaleDerivativeTailFormula X hXI q hq.le W hW 0 r le_rfl hr0 hWI).1
  have hInc := Bridges.positiveDiscountScaleUnbounded X p q b hR.1 hb hp.1.2 hTail W hW
  have hD := Bridges.positiveScaleDerivativeTail X hXI q b r hq.le hb hr0.le W hW hInc
    (hD0.mono_set (Ioi_subset_Ioi hb))
  obtain ⟨C,hC,hLC,_⟩ := Bridges.tiltedScalePositiveLimit X hXI q hq p hp W hW hMW
  obtain ⟨D,hD',hLD,_⟩ := Bridges.tiltedScalePositiveLimit Y hYI q hq r hrY V hVY hMV
  exact ⟨hR.1,hR.2,hMW,hMV,hD0,hD,C,D,hC,hD',hLC,hLD⟩
