-- Prove2me | solution 1 for SeveralComplexVariables.polydisc_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:31.048256+00:00
-- url     : https://prove2.me/submissions/6c75a7ba-3c64-4af6-b1d2-83a8b280c77a

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Theorems.hex_18.hex_66.Thm_SeveralComplexVariables_polydisc_cauchyWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : ℝ}
    (hR : 0 < R) (hw : ∀ i, ‖w i - c i‖ < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i)) :
    ((2 * π * I : ℂ) ^ n)⁻¹ •
      torusIntegral (fun z => (∏ i, (z i - w i)⁻¹) • f z) c (fun _ => R) = f w :=
  polydisc_cauchyWithRadii (fun _ => hR) hw hfc hfa
end SeveralComplexVariables
