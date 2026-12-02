-- Prove2me | solution 1 for UnitaryProducts.norm_le_one_of_isStarProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:04:20.111506+00:00
-- url     : https://prove2.me/submissions/591c7824-44c5-4aba-ac56-b115b028704d

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {p : 𝕄} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hn : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  by_contra h
  linarith [mul_lt_mul_of_pos_left (not_le.mp h) (zero_lt_one.trans (not_le.mp h))]
end UnitaryProducts
