-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_centered_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:10:51.554428+00:00
-- url     : https://prove2.me/submissions/26661a8e-919a-4401-ac8d-0246bb4f7f6b

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal


set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2), (t : ℂ) * Complex.exp (I * x * (t : ℂ))) =
      Complex.exp (I * x / 2) * ((1 / 2 : ℂ) / (I * x) + 1 / (x : ℂ)^2) -
      Complex.exp (-(I * x / 2)) * ((-1 / 2 : ℂ) / (I * x) + 1 / (x : ℂ)^2) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  let P : ℝ → ℂ := fun t ↦ Complex.exp (I * x * (t : ℂ)) *
    ((t : ℂ) / (I * x) + 1 / (x : ℂ)^2)
  have hd (t : ℝ) : HasDerivAt P ((t : ℂ) * Complex.exp (I * x * (t : ℂ))) t := by
    have he := (((Paper.hasDerivAt_ofReal t).const_mul (I * (x : ℂ))).cexp).mul
      (((Paper.hasDerivAt_ofReal t).div_const (I * (x : ℂ))).add_const (1 / (x : ℂ)^2))
    refine he.congr_deriv ?_
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((show Continuous _ by fun_prop).intervalIntegrable _ _)]
  dsimp [P]
  push_cast
  congr 2 <;> ring
end UnitaryProducts.Prose
