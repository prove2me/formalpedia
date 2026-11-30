-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreChartSheetCompare_of_segreSheetFormCompare_3d6479ef56a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:08:06.781736+00:00
-- url     : https://prove2.me/submissions/dd9c7c40-a8ab-463d-8864-8e653dfa81d0

import Mathlib
import Definitions.hex_3c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartSheetCompare
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Definitions.hex_13.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartSheetCompare
import Theorems.hex_e4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_hessC_congr_germ_821fef4967c6
import Theorems.hex_53.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_eq_segre_chartLift_0299891c3712
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e3.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_chartLift_blockNonzero_4a49d0f77c5b
import Theorems.hex_44.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_chart_coord_eq_one_2829753f3694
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm pot segre)
open ComplexSets Matrix Filter Topology
open SegreChartSheetComparison
namespace GroundTheory.Heights₂.Heights
namespace SegreChartSheetCompare
theorem _root_.solution (hF : SegreSheetFormCompare.Statement) :
    SegreChartSheetCompare.Statement := by
  intro K _ _ ι _ P e m σ i L hL
  obtain ⟨C, hC⟩ := hF K ι e L hL
  refine ⟨|C|, fun J hJ A x s hx hs => ?_⟩
  obtain ⟨U, hU, hyU, hsd, hsx, hsU, -⟩ := hs
  set z : (Fin e → ℂ) → (Σ k, ι k) → ℂ := chartLift σ i ∘ s with hzdef
  have hz : DifferentiableOn ℂ z U :=
    differentiableOn_pi.2 fun p => (differentiableOn_pi.1 hsd) (σ.symm (Function.update i p.1 p.2))
  have hblk : ∀ k, ∃ j, z (A *ᵥ x) ⟨k, j⟩ ≠ 0 := by
    have h1 : s (A *ᵥ x) (σ.symm i) = 1 := by rw [hsx]; exact chart_coord_eq_one hJ hx
    exact chartLift_blockNonzero σ i h1
  have h1 := hC z U (A *ᵥ x) hU hyU hz hblk
  have hfs : (fun w => Real.log ((HermNorm.std m).dualNorm w)) ∘ s =ᶠ[𝓝 (A *ᵥ x)]
      (fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z := by
    filter_upwards [hU.mem_nhds hyU] with y' hy'
    have he := eq_segre_chartLift hJ (hsU y' hy').2
    simp only [Function.comp_apply, hzdef]
    congr 1
    have hd : (HermNorm.std m).dualNorm (s y') = √(∑ a, ‖s y' a‖ ^ 2) := by
      simp [HermNorm.dualNorm, HermNorm.std]
    rw [hd]
    congr 1
    conv_lhs => rw [he]
    exact Equiv.sum_comp σ (fun i' => ‖segre (chartLift σ i (s y')) i'‖ ^ 2)
  have hden : ReciprocityTheory.AnForm.maDens
      (fun _ => (fun w => Real.log ((HermNorm.std m).dualNorm w)) ∘ s) (A *ᵥ x) =
      ReciprocityTheory.AnForm.maDens (fun _ => (fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z)
        (A *ᵥ x) := by
    unfold ReciprocityTheory.AnForm.maDens
    dsimp only
    rw [hessC_congr_germ hfs]
  have hpot : (fun k => chartPot σ i L k ∘ s) = fun j => pot L j ∘ z := rfl
  rw [hpot, hden]
  calc _ ≤ _ := h1
    _ ≤ |C * ReciprocityTheory.AnForm.maDens
          (fun _ => (fun w => Real.log (Real.sqrt (∑ i', ‖segre w i'‖ ^ 2))) ∘ z) (A *ᵥ x)| := le_abs_self _
    _ = _ := abs_mul _ _
end SegreChartSheetCompare
end GroundTheory.Heights₂.Heights
