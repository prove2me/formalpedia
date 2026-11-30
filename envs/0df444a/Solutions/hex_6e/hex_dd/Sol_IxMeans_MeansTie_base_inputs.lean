-- Prove2me | solution 1 for IxMeans.MeansTie.base_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:38:00.504237+00:00
-- url     : https://prove2.me/submissions/caff4094-5bf2-4253-b64a-ff93bdd8402f

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Theorems.hex_b0.hex_50.Thm_IxMeans_MeansTie_primeSum_tied
import Theorems.hex_9b.hex_e4.Thm_IxMeans_MeansTie_tie_and_rows
import Theorems.hex_1c.hex_f7.Thm_IxMeans_MeansTie_example_base_first_bound_eq_zero
import Theorems.hex_ab.hex_40.Thm_IxMeans_MeansTie_base_SB
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
noncomputable section
open Finset
open IxMeans IxMeans.MeansTie
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]
namespace IxMeans.MeansTie
theorem _root_.solution :
    DefTie (packOf basePack baseLeaves 0) baseLeaves ∧ Rows (packOf basePack baseLeaves 0) ∧
      (packOf basePack baseLeaves 0).PrimeSum ∧ (packOf basePack baseLeaves 0).I6 := by
  refine ⟨tie_and_rows.1, tie_and_rows.2, ?_, ?_⟩
  · rw [primeSum_tied tie_and_rows.1, base_SB]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hL : (packOf basePack baseLeaves 0).L = 4 := by
      show Real.log (Real.exp 4) = 4
      exact Real.log_exp 4
    have l2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have l3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    rw [hL]
    simp [cppDef, Leaves.vddDef, baseLeaves, C7]
    norm_num
    nlinarith
  · unfold MeansPack.I6
    have he : (packOf basePack baseLeaves 0).e = 0 := rfl
    rw [he, example_base_first_bound_eq_zero]
    simp only [Finsupp.support_zero, Finset.sum_empty, mul_zero, zero_add]
    show (0 : ℝ) ≤ Leaves.PPeDef baseLeaves _ + XWDef _
    simp [Leaves.PPeDef, XWDef, Leaves.rdDef, baseLeaves, basePack, MeansPack.L]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
end IxMeans.MeansTie
