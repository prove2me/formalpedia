-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.SN.phi_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:01.170861+00:00
-- url     : https://prove2.me/submissions/1e1d2e98-ed81-4104-aeb3-cb2b7f4f6ccc

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_a8.hex_ab.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_Rn_zero
import Theorems.hex_65.hex_15.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_mMap_zero
import Theorems.hex_17.hex_fa.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_psi_one
import Theorems.hex_43.hex_13.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_psiH_zero
import Theorems.hex_e3.hex_09.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_muXi_univ
import Theorems.hex_b1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_psi_one
import Theorems.hex_a2.hex_cd.Thm_Formalism_QuantumDeterminants_BesselUnipotentEquiv_psi_one
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.SN
noncomputable section
namespace Formalism.FourierDecayAlt.P.Dx1.SN
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (k : ℕ) {p : ℕ} (hp : p = 0) (ρ : ℕ)
    (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (z z' : Fin (2 * (p + 0 + ρ) + k + 1) → ℂ)
    (hz : inWb k (p + 0 + ρ) z) (hz' : inWb k (p + 0 + ρ) z') (F₁ : B.Mat k (p + 0 + ρ) → E)
    (Z : G.Mat 0) (γ : B.Mat k ρ) :
    U.PhiFun k (p := p) (s := 0) ρ σ d z z' F₁ Z γ = F₁ (castM (by omega) γ) := by
  subst hp
  unfold U.PhiFun
  have hint : ∀ ξ : U.Xi k 0 0 ρ σ, U.psiStar k ρ σ z z' ξ • F₁ (U.gaXi k ρ σ d ξ Z γ) =
      F₁ (castM (by omega) γ) := by
    intro ξ
    have h1 : U.gaXi k ρ σ d ξ Z γ = castM (by omega) γ := by
      unfold U.gaXi
      rw [Rn_zero k (0 + 0) ρ rfl, Rn_zero k (0 + 0) ρ rfl, inv_one, one_mul, mul_one,
        mMap_zero k (0 + 0) ρ rfl]
    have h2 : U.psiStar k ρ σ z z' ξ = 1 := by
      unfold U.psiStar
      rw [Rn_zero k (0 + 0) ρ rfl, Rn_zero k (0 + 0) ρ rfl, psi_one _ _ _ hz, psi_one _ _ _ hz', psiH_zero]
      simp
    rw [h1, h2, one_smul]
  simp_rw [hint]
  rw [integral_const]
  simp [Measure.real, muXi_univ]
end Formalism.FourierDecayAlt.P.Dx1.SN
