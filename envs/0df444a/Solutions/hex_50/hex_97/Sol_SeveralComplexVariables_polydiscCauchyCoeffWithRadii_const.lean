-- Prove2me | solution 1 for SeveralComplexVariables.polydiscCauchyCoeffWithRadii_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:40:42.651863+00:00
-- url     : https://prove2.me/submissions/355123c1-ddc5-4abd-bb10-a197ecf34e73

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
namespace SeveralComplexVariables
theorem _root_.solution (f : (Fin d → ℂ) → E) (c : Fin d → ℂ)
    (R : ℝ) (m : Fin d → ℕ) :
    polydiscCauchyCoeffWithRadii f c (fun _ => R) m = polydiscCauchyCoeff f c R m := rfl
end SeveralComplexVariables
