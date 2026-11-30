-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_image_eq_e35e641c6cb1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:05.872017+00:00
-- url     : https://prove2.me/submissions/e96d20e2-56ec-4338-95c9-88f18301a778

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_e2.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_smul_15fe9bc78ab7
import Theorems.hex_f6.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_pos_d9d62fdd0810
import Theorems.hex_c4.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_smul_16fa7855773c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) :
    proj '' mcPts P = proj '' unitPts P := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hpos := blkSq_pos (ι := ι) hz.1
    let c : K → ℂ := fun k => (((Real.sqrt (blkSq z k))⁻¹ : ℝ) : ℂ)
    have hc : ∀ k, c k ≠ 0 := fun k =>
      Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hpos k)).ne')
    refine ⟨torusSmul c z, ⟨mcPts_smul hP c hc hz, fun k => ?_⟩, proj_smul c hc z⟩
    rw [blkSq_smul]
    have hn : ‖c k‖ = (Real.sqrt (blkSq z k))⁻¹ := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (hpos k)))
    rw [hn, inv_pow, Real.sq_sqrt (hpos k).le, inv_mul_cancel₀ (hpos k).ne']
  · exact Set.image_mono fun z hz => hz.1
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
