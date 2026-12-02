-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_osc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:46.883753+00:00
-- url     : https://prove2.me/submissions/c372becf-8066-4d8a-9c74-43ce3e8ca72a

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Theorems.hex_4d.hex_a5.Thm_UnitaryProducts_inverseLevelTime_band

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
    (hT : 0 ≤ T) (hφ : MonotoneOn φ (Icc 0 T)) (hj : j < n)
    {x y : ℝ} (hx : inverseLevelTime φ T n j < x) (hxy : x ≤ y)
    (hy : y < inverseLevelTime φ T n (j + 1)) :
    φ y - φ x ≤ (φ T - φ 0) / n := by
  obtain ⟨hlo, _, hhi⟩ := inverseLevelTime_band hT hφ hj hx hxy hy
  have h := sub_le_sub hhi hlo
  rwa [sub_sub_sub_cancel_right, show ((j : ℝ) + 1) * (φ T - φ 0) / n - (j : ℝ) * (φ T - φ 0) / n
    = (φ T - φ 0) / n by ring] at h
end UnitaryProducts
