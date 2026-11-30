-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_PushForwardOpen_hyps_inhabited_7418cd2b398c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:57:12.527046+00:00
-- url     : https://prove2.me/submissions/9e20eb08-2dc2-4188-971b-75119afd7c6b

import Mathlib
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_93.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_KerEqBotOfCoord
import Definitions.hex_52.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsPushForwardOpen
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
import Definitions.hex_27.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularFibre
import Definitions.hex_2b.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularDens
import Definitions.hex_a2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_DivPushResSideInhabitants
import Theorems.hex_6b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Targets_PushForwardOpen_det_fderiv_oneVariable_ne_zero_c5cb4f8989fc
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_bd.hex_b5.Thm_ReciprocityTheory_AnForm_M_projLine_analyticAt_const_apply_zero
import Theorems.hex_1f.hex_81.Thm_ReciprocityTheory_AnForm_M_projLine_analyticAt_const_inv_apply_zero
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.Targets
namespace PushForwardOpen
theorem _root_.solution :
    (∀ i : Fin 1, IsPotential p1 ((fun _ : Fin 1 => fsPot) i)) ∧
    IsOpen PushForwardOpen.finitePlane ∧
    (∀ x ∈ PushForwardOpen.finitePlane, ∀ j, x ∈ (p1.chart j).source →
      AnalyticAt ℂ (PushForwardOpen.projLineAffineCoordinate ∘ (p1.chart j).symm) (p1.chart j x) ∧
        LinearMap.det (fderiv ℂ (PushForwardOpen.projLineAffineCoordinate ∘ (p1.chart j).symm) (p1.chart j x) :
          (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) ≠ 0) ∧
    (∀ j, ∀ᵐ u, u ∈ (p1.chart j).target → (p1.chart j).symm u ∉ PushForwardOpen.finitePlane →
      locDens p1 (fun _ : Fin 1 => fsPot) j u = 0) ∧
    (∀ᵐ y, (PushForwardOpen.projLineAffineCoordinate ⁻¹' {y} ∩ PushForwardOpen.finitePlane).Finite) ∧
    MIntegrable p1 (fun _ : Fin 1 => fsPot) (fun _ => (1 : ℝ)) := by
  refine ⟨fun _ => projLine_isSmoothPotential, OnePoint.isOpen_range_coe, ?_, ?_, ?_,
    mIntegrableCont p1 _ (fun _ => projLine_isSmoothPotential) _ continuous_const⟩
  · rintro _ ⟨z, rfl⟩ j hj
    fin_cases j
    · have e : PushForwardOpen.projLineAffineCoordinate ∘ projectiveLineChartAtZero.symm =
          fun v : Fin 1 → ℂ => fun _ : Fin 1 => id (v 0) := rfl
      change AnalyticAt ℂ (PushForwardOpen.projLineAffineCoordinate ∘ projectiveLineChartAtZero.symm) (projectiveLineChartAtZero z) ∧
        LinearMap.det (fderiv ℂ (PushForwardOpen.projLineAffineCoordinate ∘ projectiveLineChartAtZero.symm) (projectiveLineChartAtZero z) :
          (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) ≠ 0
      rw [e]
      exact ⟨projLine_analyticAt_const_apply_zero _, PushForwardOpen.det_fderiv_oneVariable_ne_zero (hasDerivAt_id _)
        one_ne_zero⟩
    · have hz : z ≠ 0 := fun h => hj (by rw [h])
      have e : PushForwardOpen.projLineAffineCoordinate ∘ projectiveLineChartAtInfinity.symm =
          fun v : Fin 1 → ℂ => fun _ : Fin 1 => (v 0)⁻¹ := by
        funext v i
        simp [PushForwardOpen.projLineAffineCoordinate]
      have hw : (projectiveLineChartAtInfinity (z : OnePoint ℂ)) 0 ≠ 0 := by
        simp [projLineChart1_apply, hz]
      change AnalyticAt ℂ (PushForwardOpen.projLineAffineCoordinate ∘ projectiveLineChartAtInfinity.symm) (projectiveLineChartAtInfinity z) ∧
        LinearMap.det (fderiv ℂ (PushForwardOpen.projLineAffineCoordinate ∘ projectiveLineChartAtInfinity.symm) (projectiveLineChartAtInfinity z) :
          (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) ≠ 0
      rw [e]
      exact ⟨projLine_analyticAt_const_inv_apply_zero hw, PushForwardOpen.det_fderiv_oneVariable_ne_zero (hasDerivAt_inv hw)
        (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hw)))⟩
  · intro j
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Fin 1 → ℂ))] with u hu _ hO
    exfalso
    fin_cases j
    · exact hO ⟨u 0, rfl⟩
    · refine hu (Set.mem_singleton_iff.2 (funext fun i => ?_))
      rw [Subsingleton.elim i 0]
      by_contra h
      exact hO (projLineChart1_symm_mem_range.2 h)
  · refine Filter.Eventually.of_forall fun y => Set.Subsingleton.finite ?_
    rintro _ ⟨h1, a, rfl⟩ _ ⟨h2, b, rfl⟩
    have ha : a = y 0 := congrFun (Set.mem_singleton_iff.1 h1) 0
    have hb : b = y 0 := congrFun (Set.mem_singleton_iff.1 h2) 0
    rw [ha, hb]
end PushForwardOpen
end GroundTheory.Heights₂.Heights.Targets
