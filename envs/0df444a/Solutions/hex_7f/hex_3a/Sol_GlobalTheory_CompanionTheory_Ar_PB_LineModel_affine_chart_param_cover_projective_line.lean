-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.LineModel.affine_chart_param_cover_projective_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:10:08.186072+00:00
-- url     : https://prove2.me/submissions/bd0bee06-dceb-452d-8111-bbc0499201f8

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
theorem _root_.solution : IsParamCover p1 (fun _ => Set.univ) (fun n => if n = 0 then Set.univ else ∅)
    (fun _ => projectiveLineChartAtZero.symm) := by
  refine ⟨fun _ => ⟨isOpen_univ, projectiveLineChartAtZero.continuousOn_symm, projectiveLineChartAtZero.symm.injOn, fun j => p1.holo (0 : Fin 2) j⟩,
    fun n => ⟨by by_cases hn : n = 0 <;> simp [hn], Set.subset_univ _⟩, fun n n' h => ?_, fun j => ?_⟩
  · by_cases hn : n = 0
    · have hn' : n' ≠ 0 := fun e => h (hn.trans e.symm)
      simp [hn']
    · simp [hn]
  · have hsub : (⋃ n : ℕ, projectiveLineChartAtZero.symm '' (if n = 0 then Set.univ else ∅ : Set (Fin 1 → ℂ)))ᶜ ⊆
        (Set.range ((↑) : ℂ → OnePoint ℂ))ᶜ := by
      refine Set.compl_subset_compl.2 ?_
      rintro _ ⟨z, rfl⟩
      exact Set.mem_iUnion.2 ⟨0, fun _ => z, by simp, rfl⟩
    refine measure_mono_null (t := {0}) ?_ (measure_singleton _)
    rintro w ⟨-, hw⟩
    have hw' := hsub hw
    fin_cases j
    · exact absurd ⟨w 0, rfl⟩ hw'
    · have : w 0 = 0 := by
        by_contra hc
        exact hw' (projLineChart1_symm_mem_range.2 hc)
      funext i
      fin_cases i
      exact this
end GlobalTheory.CompanionTheory.Ar.PB.LineModel
