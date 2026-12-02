-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:03.759522+00:00
-- url     : https://prove2.me/submissions/96eeb5a6-cced-4741-aa48-2c758eaa6ed7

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
theorem _root_.solution (φ : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    inverseLevelTime φ T n 0 = 0 := by simp [inverseLevelTime]
end UnitaryProducts
