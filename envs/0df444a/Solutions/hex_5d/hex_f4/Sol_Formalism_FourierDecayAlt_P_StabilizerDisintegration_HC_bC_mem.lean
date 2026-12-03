-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.bC_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:32.458578+00:00
-- url     : https://prove2.me/submissions/3b46a554-0b62-4177-b114-e050cee282c6

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_9f.hex_3f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_det_UT
import Theorems.hex_64.hex_51.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_mem
import Theorems.hex_75.hex_6b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_UT_mul
import Theorems.hex_aa.hex_84.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_mul
import Theorems.hex_ed.hex_ba.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_UT
import Theorems.hex_1f.hex_b9.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_inv
import Theorems.hex_f2.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_N
import Theorems.hex_9e.hex_6e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_u
import Theorems.hex_e9.hex_7b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_bC_eq
import Theorems.hex_14.hex_90.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_uMap_mul
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {a : B.Mat k r} (ha : a ∈ Nset k r)
    (u : G.UT (r + 1) → ℂ) : bC z a u ∈ C2.N0set k r z := by
  have hN := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have hA := uMap_UT hz ha
  have hAU := UT_mul hA (upper_mem u)
  have hT1 := tau_N hz hAU
  have hT0 := tau_N hz (upper_mem u)
  rw [bC_eq hz ha]
  have hmem1 : (C2.tauM k r z (C2.uMap k r z a * G.upper u))⁻¹ * a ∈ Nset k r := hN.mul_mem _ (hN.inv_mem _ hT1) _ ha
  refine ⟨hN.mul_mem _ hmem1 _ hT0, ?_⟩
  rw [uMap_mul hz hmem1 hT0, uMap_mul hz (hN.inv_mem _ hT1) ha, uMap_inv hz hT1, tau_u hz hAU, tau_u hz (upper_mem u)]
  have hdet : IsUnit (C2.uMap k r z a * G.upper u).det := by rw [det_UT hAU]; exact isUnit_one
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
