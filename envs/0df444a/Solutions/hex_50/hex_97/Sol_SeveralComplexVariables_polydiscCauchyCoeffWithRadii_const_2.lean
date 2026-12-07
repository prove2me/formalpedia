-- Prove2me | solution 2 for SeveralComplexVariables.polydiscCauchyCoeffWithRadii_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:33:03.897393+00:00
-- url     : https://prove2.me/submissions/59146524-a7dd-4526-98ef-a947f1ff1215

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (f : (Fin d → ℂ) → E) (c : Fin d → ℂ)
    (R : ℝ) (m : Fin d → ℕ) :
    polydiscCauchyCoeffWithRadii f c (fun _ => R) m = polydiscCauchyCoeff f c R m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
