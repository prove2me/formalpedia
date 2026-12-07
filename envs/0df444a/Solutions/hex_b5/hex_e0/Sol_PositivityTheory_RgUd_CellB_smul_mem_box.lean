-- Prove2me | solution 1 for PositivityTheory.RgUd.CellB.smul_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:52.983686+00:00
-- url     : https://prove2.me/submissions/51c7071b-d086-4154-82d2-64655c900ed7

import Mathlib
import Definitions.hex_a8.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_DistribHaarCharPi
import Definitions.hex_31.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_IsBlockShapeOneAdd
import Theorems.hex_52.hex_26.Thm_PositivityTheory_RgUd_CellB_mem_box
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_54.hex_e2.Thm_GroundTheory_Automorphic_Measures_mem_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SmGL ValuativeRel
open scoped Pointwise
noncomputable section
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellB
variable {k : Type} [Field k]
variable {r m : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellB
theorem _root_.solution {ι : Type} {γ : ValueGroupWithZero k} (z : kˣ) (hz : valuation k (z : k) ≤ 1) {Y : ι → k}
    (hY : Y ∈ box ι γ) : z • Y ∈ box ι γ := by
  rw [mem_box] at hY ⊢
  intro i
  rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul]
  calc valuation k (z : k) * valuation k (Y i) ≤ 1 * γ := mul_le_mul' hz (hY i)
    _ = γ := one_mul γ
end PositivityTheory.RgUd.CellB
