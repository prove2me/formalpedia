-- Prove2me | solution 3 for UnitaryProducts.inverseLevelTime_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:19.171488+00:00
-- url     : https://prove2.me/submissions/da7ecf7d-c157-450a-a04a-1755a92212ae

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
theorem solution (φ : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    inverseLevelTime φ T n 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold inverseLevelTime; first | rfl | simp_all | ring | omega | grind | aesop)
