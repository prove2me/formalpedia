-- Prove2me | solution 1 for UnitaryProducts.commute_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:50.033157+00:00
-- url     : https://prove2.me/submissions/0f29939e-7133-4b2d-8834-bd707e7d47db

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (G : 𝕄) (u : ℝ) : Commute (-I • G) (evol G u) :=
  ((Commute.refl (-I • G)).smul_right (u : ℝ)).exp_right
end UnitaryProducts
