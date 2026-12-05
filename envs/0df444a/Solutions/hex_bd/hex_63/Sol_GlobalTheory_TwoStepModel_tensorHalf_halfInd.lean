-- Prove2me | solution 1 for GlobalTheory.TwoStepModel.tensorHalf_halfInd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:57:57.714114+00:00
-- url     : https://prove2.me/submissions/74caed8e-abb2-4a87-a3b1-02490e025416

import Mathlib
import Definitions.hex_2e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompRestrictToHalfLatticeIndicator
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompTensorHalf
import Theorems.hex_3b.hex_3f.Thm_GlobalTheory_ExportSeries_restrictHalf_apply
import Theorems.hex_6e.hex_d0.Thm_GlobalTheory_TwoStepModel_tensorHalf_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.TwoStepModel
variable {D : D7} {m n : ℕ}
open GlobalTheory.ExportSeries.RestrictHalfModel
theorem solution (a' b : AE D) (Λ : AddSubgroup (Mx D m n)) (Ψ : Mx D m n → ℂ) :
    tensorHalf a' b Ψ ((1 : ℂ) • halfInd a' Λ) = restrictHalf b a' Λ Ψ := by
  funext x
  simp only [tensorHalf_apply, restrictHalf_apply, one_smul, add_comm b a']
  ring
