-- Prove2me | solution 1 for UnitaryProducts.projector_leakage_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:26.7741+00:00
-- url     : https://prove2.me/submissions/86f01036-a51d-4e18-a3ab-68cc979e2547

module
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Theorems.hex_24.hex_a8.Thm_UnitaryProducts_Prose_norm_orthogonal_projector_le

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {W V P Q : 𝕄} {e : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hWV : ‖W - V‖ ≤ e) :
    |‖(1 - Q) * W * P‖ - ‖(1 - Q) * V * P‖| ≤ e := by
  have hp := Prose.norm_orthogonal_projector_le hP.isSelfAdjoint hP.isIdempotentElem.eq
  have hq := Prose.norm_orthogonal_projector_le hQ.one_sub.isSelfAdjoint
    hQ.one_sub.isIdempotentElem.eq
  have hb : ‖(1 - Q) * (W - V) * P‖ ≤ ‖W - V‖ := by
    calc
      _ ≤ (1 * ‖W - V‖) * 1 :=
        norm_mul_le_of_le (norm_mul_le_of_le hq (le_refl _)) hp
      _ = _ := by rw [one_mul, mul_one]
  refine (abs_norm_sub_norm_le _ _).trans
    (le_of_eq_of_le ?_ (hb.trans hWV))
  simp only [mul_sub, sub_mul]
end UnitaryProducts
