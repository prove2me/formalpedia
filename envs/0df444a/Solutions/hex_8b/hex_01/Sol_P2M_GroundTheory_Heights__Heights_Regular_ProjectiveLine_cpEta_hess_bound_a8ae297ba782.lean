-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_hess_bound_a8ae297ba782
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:43.664696+00:00
-- url     : https://prove2.me/submissions/7eb6e7c4-6661-47eb-8e01-48c8fc7bd945

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
import Theorems.hex_3b.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
namespace GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
theorem _root_.solution (j k : Fin 2) : ∃ M : ℝ, ∀ x ∈ cpMid j ∩ cpMid k,
    ‖fderiv ℝ (fderiv ℝ (cpEta j ∘ (sChart k).symm)) (sChart k x)‖ ≤ M := by
  set O := (sChart k).target ∩ (sChart k).symm ⁻¹' (sChart j).source with hOdef
  have hO : IsOpen O := (sChart k).isOpen_inter_preimage_symm (sChart j).open_source
  have hF : ContDiffOn ℝ ∞ (cpEta j ∘ (sChart k).symm) O := by
    have hlin : ContDiff ℝ ∞ (fun y : Fin 1 → ℂ => (2 : ℂ) • y) := contDiff_const_smul _
    have hT := (transition_contDiffOn k j).comp hlin.contDiffOn (s := O) (fun y hy => hy.2.1)
    exact (cpBump.contDiff.comp_contDiffOn hT).sub contDiffOn_const
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ (cpEta j ∘ (sChart k).symm)) y) O :=
    (hF.fderiv_of_isOpen hO (m := 1) (by decide)).continuousOn_fderiv_of_isOpen hO le_rfl
  set K := sChart k '' (closure (cpMid j) ∩ closure (cpMid k)) with hKdef
  have hKc : IsCompact K :=
    (isClosed_closure.inter isClosed_closure).isCompact.image_of_continuousOn
      ((sChart k).continuousOn.mono fun x hx => cpCharts.closure_mid k hx.2)
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    have hxk : x ∈ (sChart k).source := cpCharts.closure_mid k hx.2
    refine ⟨(sChart k).map_source hxk, ?_⟩
    show (sChart k).symm (sChart k x) ∈ (sChart j).source
    rw [(sChart k).left_inv hxk]
    exact cpCharts.closure_mid j hx.1
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => fderiv ℝ (fderiv ℝ (cpEta j ∘ (sChart k).symm)) y) (by exact hcont.mono hKO)
  exact ⟨M, fun x hx => hM _ ⟨x, ⟨subset_closure hx.1, subset_closure hx.2⟩, rfl⟩⟩
end GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
