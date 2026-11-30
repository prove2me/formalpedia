-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.emb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:27:51.315041+00:00
-- url     : https://prove2.me/submissions/fbdc6655-16ad-40ce-8903-030581e31fac

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Theorems.hex_50.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_wI_midx
import Theorems.hex_86.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_emb_out_col
import Theorems.hex_8e.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_emb_out_row
import Theorems.hex_c3.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_emb_mid
import Theorems.hex_f2.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Em_mul_mid
import Theorems.hex_27.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Em_mul_out
import Theorems.hex_4c.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_mul_EmT_mid
import Theorems.hex_ad.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_mul_EmT_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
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
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
