-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmD_eab_cJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:31:07.510774+00:00
-- url     : https://prove2.me/submissions/cf0bcc26-b207-4d28-8949-d157945bb406

import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
import Theorems.hex_fd.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmD_cJ_lin
import Theorems.hex_f7.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmD_rd_cJ
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (x₁ y : Fin (2 * r + k + 1) → ℂ) (a b : Fin (2 * r + k + 1)) {g : Mat k r}
    (hg : Formalism.REAL.inUJ ε g) : Formalism.REAL.Eab ε a b (cJ ε x₁ y) g = cJ ε x₁ (Matrix.single a b 1 *ᵥ y) g := by
  rw [Formalism.REAL.lie_derivative_def, tmD_rd_cJ x₁ y (Formalism.REAL.real_part_single_mem ε a b) hg, tmD_rd_cJ x₁ y (Formalism.REAL.imaginary_part_single_mem ε a b) hg,
    ← tmD_cJ_lin]
  congr 1
  have hZ := (Formalism.REAL.complex_parts_mem_lie_algebra_holds _ ε (Matrix.single a b 1)).2.2.1
  rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec, ← hZ]
end ReciprocityTheory.ChartRestriction.DS.Lap
