-- Prove2me | solution 1 for UnitaryProducts.toEuclideanCLM_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:42.356175+00:00
-- url     : https://prove2.me/submissions/3eb83f38-3f58-4a74-901a-667a2fcfd83f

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
theorem _root_.solution {M N : 𝕄} (h : ∀ v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M
    v = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) N v) : M = N :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).injective (ContinuousLinearMap.ext h)
end UnitaryProducts
