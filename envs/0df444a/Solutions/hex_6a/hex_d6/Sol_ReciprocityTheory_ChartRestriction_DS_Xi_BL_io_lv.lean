-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.io_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:59:33.660797+00:00
-- url     : https://prove2.me/submissions/4f8cb41f-0fd5-4e3f-b9aa-f260eeb3e404

import Definitions.hex_84.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_InductiveHeisenbergInputs
import Definitions.hex_62.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_MatExtBvec
import Theorems.hex_97.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_sh_val
import Theorems.hex_0b.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_exists_sh
import Theorems.hex_1f.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_sum_sh
import Theorems.hex_22.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_lv_in
import Theorems.hex_0d.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_lv_out
import Theorems.hex_3b.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_io_in
import Theorems.hex_a5.hex_cf.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Xi_BL_io_out__2641bc948268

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
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Xi.BL
variable {k r' : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Xi.BL
theorem _root_.solution (g : Mat k r') (v : Fin (2 * r' + k + 1) → ℂ) :
    ιLev k 1 r' g *ᵥ liftVec k 1 r' v = liftVec k 1 r' (g *ᵥ v) := by
  funext p
  simp only [mulVec, dotProduct]
  rw [sum_sh _ (fun q hq => by rw [lv_out v q (by omega), mul_zero]) (fun q hq => by rw [lv_out v q (by omega), mul_zero])]
  by_cases hp : 1 ≤ p.val ∧ p.val < 2 * r' + k + 1 + 1
  · obtain ⟨p', rfl⟩ := exists_sh p hp
    rw [lv_in]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [io_in, lv_in]
  · rw [lv_out _ p (by omega)]
    exact Finset.sum_eq_zero fun q _ => by
      rw [io_out' g p _ (by omega), if_neg (fun h => by rw [h, sh_val] at hp; omega), zero_mul]
end ReciprocityTheory.ChartRestriction.DS.Xi.BL
