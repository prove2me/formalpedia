-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.C2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:21:42.073279+00:00
-- url     : https://prove2.me/submissions/29c1c149-cae5-4e44-8c2f-1147fbe9fabc

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
import Theorems.hex_ca.hex_ce.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_GG_alpha
import Theorems.hex_3d.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_GG_nabs
import Theorems.hex_c0.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_GG_zGinab
import Theorems.hex_f2.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_kappa_of_weight_function
import Theorems.hex_bc.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_kap_aC
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
theorem _root_.solution (hRel : d.Rel) (hTT : d.L.TT = (P.TT : ℂ)) :
    d.L.GG * (d.L.nabs * (d.L.ζb * d.L.GGi) + d.L.ζ * d.L.GGi * d.L.nab) +
      d.L.GG * d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) * (d.L.ζ * d.L.GGi * (d.L.ζb * d.L.GGi)) +
      d.L.GGi * d.κ (fun ρ => (P.TT : ℂ) * (((absTy P ρ : ℝ) : ℂ) - 1 - sumU P)) = ThetaC d := by
  have hKG : d.L.GG * d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) = d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) * d.L.GG :=
    (hRel.2.1 _ d.L.GG (Or.inl (by simp [R.LevelData.fns]))).eq.symm
  have hKGi : d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) * d.L.GGi = d.L.GGi * d.κ (fun ρ => ((absTy P ρ : ℝ) : ℂ)) :=
    (hRel.2.1 _ d.L.GGi (Or.inl (by simp [R.LevelData.fns]))).eq
  unfold ThetaC
  rw [kappa_of_weight_function, kap_aC, mul_add, GG_nabs, GG_zGinab, hKG, mul_assoc (d.κ _) d.L.GG, GG_alpha, hTT]
  simp only [Algebra.algebraMap_eq_smul_one, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_sub, smul_add, smul_smul, hKGi, mul_assoc]
  module
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
