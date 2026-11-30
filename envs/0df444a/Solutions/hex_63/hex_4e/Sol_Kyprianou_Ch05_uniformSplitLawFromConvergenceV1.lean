-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitLawFromConvergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:06.707679+00:00
-- url     : https://prove2.me/submissions/cc4fa739-4fef-4729-8f39-df348662e351

import Theorems.hex_09.hex_de.Thm_Kyprianou_Ch05_uniformSplitLawFromTestEqualityV1
import Theorems.hex_33.hex_c2.Thm_Kyprianou_Ch05_uniformSplitTestIdentityV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
/-- Uniform split law from joint and jump limit tests. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (V W Z Uunif : Omega → Real)
    (hV : Measurable V) (hW : Measurable W)
    (hZ : Measurable Z) (hU : Measurable Uunif)
    (hUniform : Measure.map Uunif P = (volume : Measure Real).restrict (Icc (0 : Real) 1))
    (hIndependent : ∀ (A : Set Real) (B : Set (Real × Real × Real)),
      MeasurableSet A → MeasurableSet B →
      P {w | Uunif w ∈ A ∧ (V w,W w,Z w) ∈ B} =
        P {w | Uunif w ∈ A} * P {w | (V w,W w,Z w) ∈ B})
    (Pi : Measure Real) [SigmaFinite Pi] (d mu : Real)
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (E : (Real × Real → Real) → Real → Real)
    (hLim : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (E f) atTop (nhds (d / mu * f (0,0) +
        (1 / mu) * (∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume))))
    (hPair : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (E f) atTop (nhds (∫ w, f (V w,W w) ∂P)))
    (hJump : ∀ g : Real → Real, Continuous g →
      (∃ M : Real, 0 ≤ M ∧ ∀ z, |g z| ≤ M) →
      Tendsto (E (fun p => g (p.1+p.2))) atTop (nhds (∫ w, g (Z w) ∂P))) :
    Measure.map (fun w => (V w,W w)) P =
      Measure.map (fun w => ((1-Uunif w)*Z w,Uunif w*Z w)) P := by
  apply uniformSplitLawFromTestEqualityV1 P V W Z Uunif hV hW hZ hU hUniform hIndependent
  have hp (k : Real × Real → Real) (hk : IsBoundedContinuousTest k) :=
    tendsto_nhds_unique (hPair k hk) (hLim k hk)
  have hz (g : Real → Real) (hc : Continuous g)
      (hb : ∃ M : Real, 0 ≤ M ∧ ∀ z, |g z| ≤ M) := by
    have htest : IsBoundedContinuousTest (fun p : Real × Real => g (p.1+p.2)) :=
      ⟨hc.comp (continuous_fst.add continuous_snd), by
        obtain ⟨M,hM,hb'⟩ := hb
        exact ⟨M,hM,fun p => hb' (p.1+p.2)⟩⟩
    simpa only [add_zero, sub_add_cancel] using
      tendsto_nhds_unique (hJump g hc hb) (hLim _ htest)
  exact uniformSplitTestIdentityV1 P V W Z Pi d mu hMoment hp hz
