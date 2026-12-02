-- Prove2me | solution 1 for UnitaryProducts.hasDerivAt_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:05:36.864834+00:00
-- url     : https://prove2.me/submissions/53931250-8c35-4028-b714-a1b6a34a5960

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
theorem _root_.solution (G : 𝕄) (u : ℝ) :
    HasDerivAt (evol G) ((-I • G) * evol G u) u :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) _ _
end UnitaryProducts
