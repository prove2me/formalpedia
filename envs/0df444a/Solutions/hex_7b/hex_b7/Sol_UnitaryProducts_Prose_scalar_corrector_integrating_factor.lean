-- Prove2me | solution 1 for UnitaryProducts.Prose.scalar_corrector_integrating_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:10:48.488513+00:00
-- url     : https://prove2.me/submissions/25affce6-2964-4f21-9ad7-c28f1ef0923e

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
theorem _root_.solution {x : ℝ} {a : ℂ} {y : ℝ → ℂ} {t : ℝ}
    (hy : HasDerivAt y ((t : ℂ) * a - I * x * y t) t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (I * x * (s : ℂ)) * y s)
      ((t : ℂ) * Complex.exp (I * x * (t : ℂ)) * a) t := by
  refine ((((Paper.hasDerivAt_ofReal t).const_mul (I * (x : ℂ))).cexp).mul hy).congr_deriv ?_
  ring
end UnitaryProducts.Prose
