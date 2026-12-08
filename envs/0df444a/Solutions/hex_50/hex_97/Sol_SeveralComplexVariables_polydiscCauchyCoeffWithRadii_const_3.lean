-- Prove2me | solution 3 for SeveralComplexVariables.polydiscCauchyCoeffWithRadii_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:25:40.499506+00:00
-- url     : https://prove2.me/submissions/4e47340c-ac4f-49d3-9b6b-63a7ec8573c6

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold polydiscCauchyCoeffWithRadii; try unfold polydiscCauchyCoeff; first | rfl | omega | ring | norm_num | simp_all | grind)
