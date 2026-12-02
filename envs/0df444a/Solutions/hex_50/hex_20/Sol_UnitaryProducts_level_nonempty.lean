-- Prove2me | solution 1 for UnitaryProducts.level_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:09.413738+00:00
-- url     : https://prove2.me/submissions/18ba851d-7c15-4ef0-acf6-247dc11db16f

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {φ : ℝ → ℝ} {T : ℝ} {n j : ℕ}
    (hT : 0 ≤ T) (hℓ : 0 ≤ φ T - φ 0) (hj : j ≤ n) :
    {x ∈ Icc 0 T | (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0}.Nonempty := by
  refine ⟨T, ⟨hT, le_rfl⟩, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hℓ
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hℓ
end UnitaryProducts
