-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_log_segre_eq_45916707081d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:13:45.225594+00:00
-- url     : https://prove2.me/submissions/998ece57-509f-48ad-91e8-d734f8419278

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_4e.hex_52.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_norm_segre_sq_0a8da578472f
import Theorems.hex_6b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_eq_smul_ins_8e07b98a62e4
import Theorems.hex_2e.hex_74.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_ins_sq_744197c12304
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution (w : (Σ k, ι k) → ℂ) (hw : ∀ k, w ⟨k, jj k⟩ ≠ 0) :
    Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2)) =
      FSG ι (nrm jj w) + ∑ k, (1 : ℝ) * Real.log ‖w ⟨k, jj k⟩‖ := by
  have he := eq_smul_ins jj w hw
  have hk : ∀ k, ∑ j, ‖w ⟨k, j⟩‖ ^ 2 =
      ‖w ⟨k, jj k⟩‖ ^ 2 * (1 + ∑ r, ‖blk ι k (nrm jj w) r‖ ^ 2) := by
    intro k
    rw [← sum_ins_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun he ⟨k, j⟩
    dsimp only at this
    rw [this, norm_mul, mul_pow]
  have hpos : ∀ k, 0 < ‖w ⟨k, jj k⟩‖ ^ 2 * (1 + ∑ r, ‖blk ι k (nrm jj w) r‖ ^ 2) := fun k =>
    mul_pos (pow_pos (norm_pos_iff.2 (hw k)) 2) (by positivity)
  have hlp : ∀ k, HilbertSamuel.ProjFS.logPot (blk ι k (nrm jj w)) =
      Real.log (1 + ∑ r, ‖blk ι k (nrm jj w) r‖ ^ 2) := fun k => rfl
  rw [sum_norm_segre_sq, Finset.prod_congr rfl fun k _ => hk k,
    Real.log_sqrt (Finset.prod_nonneg fun k _ => (hpos k).le),
    Real.log_prod (fun k _ => (hpos k).ne'), FSG, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_mul (pow_pos (norm_pos_iff.2 (hw k)) 2).ne' (by positivity), Real.log_pow, hlp]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
