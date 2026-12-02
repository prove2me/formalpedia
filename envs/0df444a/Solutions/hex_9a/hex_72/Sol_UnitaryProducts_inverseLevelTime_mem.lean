-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:09:19.345035+00:00
-- url     : https://prove2.me/submissions/e634e2c5-1ba2-4049-bb5b-5a3f240fd637

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Theorems.hex_50.hex_20.Thm_UnitaryProducts_level_nonempty
public import Theorems.hex_09.hex_af.Thm_UnitaryProducts_level_bdd

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {φ : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (hT : 0 ≤ T) (hℓ : 0 ≤ φ T - φ 0) (j : ℕ) :
    inverseLevelTime φ T n j ∈ Icc 0 T := by
  unfold inverseLevelTime
  split_ifs with hj0 hj
  · exact ⟨le_rfl, hT⟩
  · exact ⟨hT, le_rfl⟩
  · have hne := level_nonempty hT hℓ (le_of_lt (not_le.mp hj))
    exact ⟨le_csInf hne (fun _ hx ↦ hx.1.1),
      (csInf_le (level_bdd φ T n j) hne.choose_spec).trans hne.choose_spec.1.2⟩
end UnitaryProducts
