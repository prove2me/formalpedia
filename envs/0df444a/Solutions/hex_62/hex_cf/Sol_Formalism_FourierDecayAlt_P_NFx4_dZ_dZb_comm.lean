-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.dZ_dZb_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:54:04.507511+00:00
-- url     : https://prove2.me/submissions/dc2eced6-2549-4fbe-9615-50d6bc2b228b

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_81.hex_5f.Thm_Formalism_FourierDecayAlt_P_NFx4_inf_ge
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {f : ℂ → ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {w : ℂ} (hw : w ∈ U) :
    dZ (dZb f) w = dZb (dZ f) w := by
  have hfa : ContDiffAt ℝ ∞ f w := hf.contDiffAt (hU.mem_nhds hw)
  have hsymm : IsSymmSndFDerivAt ℝ f w := hfa.isSymmSndFDerivAt (by simpa using inf_ge 2)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) w :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  set D2 := fderiv ℝ (fderiv ℝ f) w with hD2
  have key : ∀ v : ℂ, HasFDerivAt (fun x => fderiv ℝ f x v) ((ContinuousLinearMap.apply ℝ ℂ v).comp D2) w :=
    fun v => (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp w hdf.hasFDerivAt
  have hb : HasFDerivAt (dZb f) ((1 / 2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ 1).comp D2 +
      Complex.I • (ContinuousLinearMap.apply ℝ ℂ Complex.I).comp D2)) w :=
    ((key 1).add ((key Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have ha : HasFDerivAt (dZ f) ((1 / 2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ 1).comp D2 -
      Complex.I • (ContinuousLinearMap.apply ℝ ℂ Complex.I).comp D2)) w :=
    ((key 1).sub ((key Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hs : D2 1 Complex.I = D2 Complex.I 1 := hsymm 1 Complex.I
  simp only [dZ, dZb, hb.fderiv, ha.fderiv, _root_.smul_apply, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hs]
  ring
end Formalism.FourierDecayAlt.P.NFx4
