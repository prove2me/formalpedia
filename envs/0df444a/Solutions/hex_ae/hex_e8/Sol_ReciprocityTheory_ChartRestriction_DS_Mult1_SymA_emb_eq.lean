-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.emb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:25:16.494486+00:00
-- url     : https://prove2.me/submissions/e66d098a-810b-4252-b3d0-d4b8db437ed8

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_fa.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MulVecApplyOfRow
import Theorems.hex_47.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_wI_midx
import Theorems.hex_a7.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_emb_out_col
import Theorems.hex_0f.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_emb_out_row
import Theorems.hex_c7.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_emb_mid
import Theorems.hex_12.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_Em_mul_mid
import Theorems.hex_2b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_Em_mul_out
import Theorems.hex_48.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_mul_EmT_mid
import Theorems.hex_4c.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_mul_EmT_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
theorem _root_.solution (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    embWb k r μ = Em k r * μ * (Em k r)ᵀ + (1 - Em k r * (Em k r)ᵀ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  by_cases hj : mid k r j
  · rw [mul_EmT_mid _ j i hj, mul_EmT_mid _ j i hj]
    by_cases hi : mid k r i
    · rw [Em_mul_mid _ i _ hi, emb_mid μ i j hi hj]
      have : Em k r i (midx hj) = if i = j then 1 else 0 := by rw [Em, wI_midx hj]
      rw [this, sub_self, add_zero]
    · rw [Em_mul_out _ i _ hi, emb_out_row μ i j hi]
      have : Em k r i (midx hj) = if i = j then 1 else 0 := by rw [Em, wI_midx hj]
      rw [this, sub_self, add_zero, if_neg (fun h => hi (by rw [h]; exact hj))]
  · rw [mul_EmT_out _ j i hj, mul_EmT_out _ j i hj, emb_out_col μ i j hj]
    ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
