-- Prove2me | solution 1 for GlobalTheory.RSnm.colSmooth_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:25:13.848225+00:00
-- url     : https://prove2.me/submissions/094b603a-d59f-4c2f-8ccd-a61ac47249a3

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnMinAbsDetInvFundamentalDomainStatement
import Definitions.hex_c2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecayStatement
import Definitions.hex_2d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMomentsStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Theorems.hex_db.hex_9d.Thm_GlobalTheory_RSnm_detAbs_pos
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_RSnm_norm_le_of_inS
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_f3.hex_bd.Thm_GlobalTheory_T_schwartz_bruhat_integrable_moments
import Theorems.hex_ba.hex_b5.Thm_GroundTheory_Automorphic_FourierWhittaker_blockMat_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_6b.hex_1d.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_apply
import Theorems.hex_6b.hex_e0.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_colGL
import Theorems.hex_19.hex_86.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_partialCoeff
import Theorems.hex_9b.hex_66.Thm_GroundTheory_Automorphic_FourierWhittaker_measurableSet_vecDomain
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt
import Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL



set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open GroundTheory.Automorphic.FourierWhittaker (colGL uMat uMat_apply colX colX_apply coe_uGL blockGL blockMat blockMat_apply
  coe_blockGL partialCoeff stepCoeff vecCoeff vecDomain vecMeasure det_uMat)
open GlobalTheory GlobalTheory.RSnm
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff_self partialCoeff_of_lt continuous_partialCoeff continuous_colGL
  vecMeasure_vecDomain measurableSet_vecDomain)
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a n m : ℕ}
namespace GlobalTheory.RSnm
theorem _root_.solution (hmn : m < n) {φ : GA E n → ℂ} (hφ : φ ∈ goodFns n) {F : (Fin m → Ad E) → ℂ}
    (hF : F ∈ GJMatrix.schwartzBruhatPi E (Fin m)) (N : ℕ) :
    ∃ C : ℝ, ∀ g, InS m g → ‖colSmooth m F φ g‖ ≤ C * (min (detAbs g) (detAbs g)⁻¹) ^ N := by
  obtain ⟨⟨L, hL, hsupp⟩, hint⟩ := GlobalTheory.T.schwartz_bruhat_integrable_moments E m F hF
  obtain ⟨C, hC0, hC⟩ := norm_le_of_inS hmn hφ hL N
  set k := n * Module.finrank ℚ E * N
  refine ⟨C * ∫ x, ‖F x‖ * (1 + ‖fun i => pInf E (x i)‖) ^ k ∂GJMatrix.adeleMeasurePi E, fun g hg => ?_⟩
  set W := (min (detAbs g) (detAbs g)⁻¹) ^ N
  have hW : 0 ≤ W := pow_nonneg (le_min (detAbs_pos g).le (inv_nonneg.2 (detAbs_pos g).le)) N
  refine (norm_integral_le_of_norm_le ((hint k).mul_const (C * W)) (.of_forall fun x => ?_)).trans_eq ?_
  · rw [norm_mul]
    by_cases hx : F x = 0
    · rw [hx, norm_zero, zero_mul, zero_mul, zero_mul]
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hC g hg x (hsupp x hx)).trans_eq ?_) (norm_nonneg _)
      ring
  · rw [integral_mul_const]
    ring
end GlobalTheory.RSnm
