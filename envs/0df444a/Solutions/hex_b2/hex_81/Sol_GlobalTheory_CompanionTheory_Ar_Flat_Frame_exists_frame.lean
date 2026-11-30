-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Frame.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:39.308898+00:00
-- url     : https://prove2.me/submissions/5cfc429a-ab5a-48a2-a401-5daa0da9e416

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
import Definitions.hex_f0.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSymplecticBasisLagrangianBetween
import Definitions.hex_45.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticUnipotentShape
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open Filter Topology Matrix Metric GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Frame
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Frame
theorem _root_.solution (L : LogPeriods n a g Λ) (c : Fin g → Λ)
    (hc : ∀ i, ∃ k : ℤ, k ≠ 0 ∧ k • c i ∈ L.W) :
    ∃ A : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball 0 1)) ∧
      ∀ w ∈ logCover L.a_le, ∀ i k, L.P w (c i) k = A (expCover a w) i k := by
  choose m hm hx using hc
  refine ⟨fun z => Matrix.of fun i => ((m i : ℂ))⁻¹ • L.s ⟨m i • c i, hx i⟩ z,
    fun i j => ?_, fun w hw i k => ?_⟩
  · have := (differentiableOn_pi.1 (L.s_hol ⟨_, hx i⟩)) j
    simpa using this.const_mul ((m i : ℂ)⁻¹)
  · have hmne : (m i : ℂ) ≠ 0 := by exact_mod_cast hm i
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, L.s_eq _ w hw]
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, inv_mul_cancel_left₀ hmne]
end GlobalTheory.CompanionTheory.Ar.Flat.Frame
