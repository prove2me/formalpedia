-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Frame.exists_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:43.685302+00:00
-- url     : https://prove2.me/submissions/861f2130-1318-4071-a812-e45cd2e0762b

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
import Theorems.hex_0c.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Flat_siegel_of_riemann
import Theorems.hex_28.hex_1b.Thm_GlobalTheory_differentiableOn_matrix_mul_apply
import Theorems.hex_a9.hex_e7.Thm_GlobalTheory_differentiableOn_nonsing_inv_apply
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_1b.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Regular_isOpen_logCover_5a352f02a4d1
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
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
theorem _root_.solution (L : LogPeriods n a g Λ) (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (B : Fin a → Matrix (Fin g) (Fin g) ℤ)
    (hsym : ∀ i j, L.E (bas (.inl i)) (bas (.inl j)) = 0 ∧ L.E (bas (.inr i)) (bas (.inr j)) = 0 ∧
      L.E (bas (.inl i)) (bas (.inr j)) = if i = j then -1 else 0)
    (hTa : ∀ i k, L.T i (bas (.inl k)) = bas (.inl k)) (hBs : ∀ i, (B i)ᵀ = B i)
    (hTb : ∀ i j, L.T i (bas (.inr j)) = bas (.inr j) + ∑ k, B i j k • bas (.inl k)) :
    ∃ Q : PeriodPolydisc n a g, (∀ i, Q.B i = B i) ∧ ∀ w ∈ logCover L.a_le, ∀ j,
      L.P w (bas (.inr j)) = ∑ k, Q.τ w j k • L.P w (bas (.inl k)) := by
  let Am : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun w => Matrix.of fun i => L.P w (bas (.inl i))
  let Bm : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun w => Matrix.of fun i => L.P w (bas (.inr i))
  have hS : ∀ w ∈ logCover L.a_le, (Am w).det ≠ 0 ∧ (Bm w * (Am w)⁻¹)ᵀ = Bm w * (Am w)⁻¹ ∧
      ((Bm w * (Am w)⁻¹).map Complex.im).PosDef := by
    intro w hw
    obtain ⟨h1, h2, h3, -⟩ := siegel_of_riemann g (Am w) (Bm w) (L.H (expCover a w)) (L.herm w hw)
      (L.pos w hw) (fun i j => ⟨(L.im w hw (bas (.inl i)) (bas (.inl j))).trans (by simp [(hsym i j).1]),
        (L.im w hw (bas (.inr i)) (bas (.inr j))).trans (by simp [(hsym i j).2.1]),
        (L.im w hw (bas (.inl i)) (bas (.inr j))).trans (by
          rw [(hsym i j).2.2]; split_ifs <;> simp)⟩)
    exact ⟨h1, h2, h3⟩
  have hU : ∀ w ∈ logCover L.a_le, IsUnit (Am w).det := fun w hw => isUnit_iff_ne_zero.2 (hS w hw).1
  have hAm : ∀ i j, DifferentiableOn ℂ (fun w => Am w i j) (logCover L.a_le) :=
    fun i j => (differentiableOn_pi.1 (L.hol (bas (.inl i)))) j
  have hBm : ∀ i j, DifferentiableOn ℂ (fun w => Bm w i j) (logCover L.a_le) :=
    fun i j => (differentiableOn_pi.1 (L.hol (bas (.inr i)))) j
  refine ⟨{ a_le := L.a_le
            τ := fun w => Bm w * (Am w)⁻¹
            analytic := fun p q => ReciprocityTheory.AnForm.Osgood.osgood n _ _ (isOpen_logCover L.a_le)
              (GlobalTheory.differentiableOn_matrix_mul_apply hBm
                (GlobalTheory.differentiableOn_nonsing_inv_apply hAm hU) p q)
            symm := fun w hw => (hS w hw).2.1
            im_posDef := fun w hw => (hS w hw).2.2
            B := B
            B_symm := hBs
            periodic := fun i w hw => ?_ }, fun _ => rfl, fun w hw j => ?_⟩
  · have h1 : Am (w + Pi.single (Fin.castLE L.a_le i) (2 * Real.pi * Complex.I)) = Am w := by
      ext p q
      simp only [Am, Matrix.of_apply, L.mono i w hw, hTa]
    have h2 : Bm (w + Pi.single (Fin.castLE L.a_le i) (2 * Real.pi * Complex.I)) =
        Bm w + (B i).map (Int.cast : ℤ → ℂ) * Am w := by
      ext p q
      simp [Am, Bm, L.mono i w hw, hTb, Matrix.mul_apply, Finset.sum_apply]
    show Bm _ * (Am _)⁻¹ = Bm w * (Am w)⁻¹ + _
    rw [h1, h2, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hU w hw), Matrix.mul_one]
  · have h1 : Bm w = (Bm w * (Am w)⁻¹) * Am w := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hU w hw), Matrix.mul_one]
    funext k
    have h2 := congrFun (congrFun h1 j) k
    rw [Matrix.mul_apply] at h2
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h2
end GlobalTheory.CompanionTheory.Ar.Flat.Frame
