-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_coverFS_locDens_8c8272be5b23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:32.884081+00:00
-- url     : https://prove2.me/submissions/918e6803-861b-4e6b-853c-c4fc1f15d46b

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_57.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsChartPartition
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyCoverMass
import Theorems.hex_11.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFSPot_contDiff_c175fc8be40f
import Theorems.hex_b5.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_local_a1ecadf89026
import Theorems.hex_80.hex_94.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_contDiffAt_47897cdc341e
import Theorems.hex_41.hex_70.Thm_ReciprocityTheory_AnForm_A_det_jacC
import Theorems.hex_9e.hex_5c.Thm_ReciprocityTheory_AnForm_A_hessC_add_re_analytic
import Theorems.hex_b9.hex_9e.Thm_ReciprocityTheory_AnForm_A_maDens_comp
import Theorems.hex_ae.hex_9f.Thm_ReciprocityTheory_AnForm_M_maDens_congr_eventuallyEq
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_AnForm_M_maDens_congr_hessC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (hFS : FubiniStudyChartDensity.Statement) {e : ℕ} {X : Type}
    [TopologicalSpace X] {A : FinHolAtlas e X} {P : LocPot X} {q : X → Fin e → ℂ} {M₀ : Set X}
    {Δ : Set (Fin e → ℂ)} {d : ℕ} (hH : FubiniStudyCoverMass.Hyp A P q M₀ Δ d) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hm : (A.chart j).symm y ∈ M₀) :
    locDens A (fun _ => P) j y =
      (e.factorial : ℝ) / (Real.pi ^ e * (1 + ∑ i, ‖q ((A.chart j).symm y) i‖ ^ 2) ^ (e + 1)) *
        ‖LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) y :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2 := by
  obtain ⟨hτ, G, hG, hev⟩ := coverFS_local hH ((A.chart j).symm y) j hy (P.mem_U _) hm
  have h1 : locDens A (fun _ => P) j y =
      maDens (fun _ => P.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y := rfl
  have h2 : maDens (fun _ => P.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y =
      maDens (fun _ => coverFSPot e ∘ (q ∘ (A.chart j).symm)) y := by
    rw [maDens_congr_eventuallyEq (fun _ => hev)]
    exact maDens_congr_hessC _ _ y fun _ =>
      ReciprocityTheory.AnForm.A.hessC_add_re_analytic _ G y (coverFS_contDiffAt hτ) hG
  have h3 := ReciprocityTheory.AnForm.A.maDens_comp (fun _ => coverFSPot e) (q ∘ (A.chart j).symm) y hτ
    fun _ => (coverFSPot_contDiff e).contDiffAt
  rw [h1, h2, h3, ReciprocityTheory.AnForm.A.det_jacC, Complex.normSq_eq_norm_sq]
  congr 1
  exact (hFS e _ 0).2
end GroundTheory.Heights₂.Heights.FourB
