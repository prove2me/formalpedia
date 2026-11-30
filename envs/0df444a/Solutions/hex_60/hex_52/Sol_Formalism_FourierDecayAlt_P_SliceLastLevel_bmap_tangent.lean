-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceLastLevel.bmap_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:40:36.767944+00:00
-- url     : https://prove2.me/submissions/3958a423-1d40-42db-81e5-e0bb2e4c8334

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Theorems.hex_0a.hex_fd.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_mem
import Theorems.hex_b0.hex_fd.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_diff
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c9.hex_47.Thm_Formalism_FourierDecayAlt_P_Ux10_cT_apply
import Theorems.hex_05.hex_84.Thm_Formalism_FourierDecayAlt_P_Ux10_mulB_apply
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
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



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r d : ℕ} {O : Set (Fin d → ℝ)} {cx : (Fin d → ℝ) → Fin r → ℂ} {μx : (Fin d → ℝ) → B.Mat k 0}
namespace Formalism.FourierDecayAlt.P.SliceLastLevel
theorem _root_.solution (hO : IsOpen O) (hcx : ContDiffOn ℝ ∞ cx O) (hμx : ContDiffOn ℝ ∞ μx O)
    (hx : ∀ x ∈ O, (∀ a, cx x a ≠ 0) ∧ μx x ∈ B.GV k 0) {x : Fin d → ℝ} (hxO : x ∈ O) (e : Fin d → ℝ) :
    B.inLie k r ((bmap k r cx μx x)⁻¹ * fderiv ℝ (bmap k r cx μx) x e) := by
  have hx1 : ∀ x ∈ O, ∀ a, cx x a ≠ 0 := fun x hxO => (hx x hxO).1
  set c := bmap k r cx μx x with hc
  set T := fderiv ℝ (bmap k r cx μx) x e with hT
  have hcG : c ∈ B.GV k r := bmap_mem hx x hxO
  have hcu : IsUnit c.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hcG
  set γ : ℝ → B.Mat k r := fun t => bmap k r cx μx (x + t • e) with hγ
  have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
    rw [one_smul] at h
    exact h
  have hγd : HasDerivAt γ T 0 :=
    (bmap_diff hO hcx hμx hx1 hxO).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hγ0 : γ 0 = c := by simp [hγ, hc]
  have h1 : HasDerivAt (fun t => Formalism.FourierDecayAlt.P.Ux10.cT k r (γ t)) (Formalism.FourierDecayAlt.P.Ux10.cT k r T) 0 :=
    (Formalism.FourierDecayAlt.P.Ux10.cT k r).hasFDerivAt.comp_hasDerivAt 0 hγd
  have h2 : HasDerivAt (fun t => Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r (γ t)) (Hpk k r))
      (Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r (γ 0)) 0 +
        Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r T) (Hpk k r)) 0 :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (fun _ => h1) (fun _ => hasDerivAt_const _ _)
  have h3 : HasDerivAt (fun t => Formalism.FourierDecayAlt.P.Ux10.mulB k r
        (Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r (γ t)) (Hpk k r)) (γ t))
      (Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r (γ 0)) (Hpk k r)) T +
        Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r (γ 0)) 0 +
          Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r T) (Hpk k r)) (γ 0)) 0 :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (fun _ => h2) (fun _ => hγd)
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), x + t • e ∈ O :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt (x := (0:ℝ))).preimage_mem_nhds
      (hO.mem_nhds (by simpa using hxO))
  have h4 : HasDerivAt (fun t => Formalism.FourierDecayAlt.P.Ux10.mulB k r
      (Formalism.FourierDecayAlt.P.Ux10.mulB k r (Formalism.FourierDecayAlt.P.Ux10.cT k r (γ t)) (Hpk k r)) (γ t)) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (Hpk k r)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    have hm : γ t ∈ B.GV k r := bmap_mem hx _ ht
    exact hm
  have hz := h3.unique h4
  simp only [Formalism.FourierDecayAlt.P.Ux10.mulB_apply, Formalism.FourierDecayAlt.P.Ux10.cT_apply, hγ0, Matrix.mul_zero, zero_add] at hz

  have hH : cᴴ * Hpk k r * c = Hpk k r := hcG
  have hci : c * c⁻¹ = 1 := Matrix.mul_nonsing_inv _ hcu
  have hci' : (c⁻¹)ᴴ * cᴴ = 1 := by rw [← conjTranspose_mul, hci, conjTranspose_one]
  have e1 : (c⁻¹)ᴴ * Hpk k r = Hpk k r * c := by
    calc (c⁻¹)ᴴ * Hpk k r = (c⁻¹)ᴴ * (cᴴ * Hpk k r * c) := by rw [hH]
      _ = ((c⁻¹)ᴴ * cᴴ) * Hpk k r * c := by simp only [Matrix.mul_assoc]
      _ = Hpk k r * c := by rw [hci', Matrix.one_mul]
  have e2 : Hpk k r * c⁻¹ = cᴴ * Hpk k r := by
    calc Hpk k r * c⁻¹ = (cᴴ * Hpk k r * c) * c⁻¹ := by rw [hH]
      _ = cᴴ * Hpk k r * (c * c⁻¹) := by simp only [Matrix.mul_assoc]
      _ = cᴴ * Hpk k r := by rw [hci, Matrix.mul_one]
  show (c⁻¹ * T)ᴴ * Hpk k r + Hpk k r * (c⁻¹ * T) = 0
  rw [conjTranspose_mul, Matrix.mul_assoc, e1, ← Matrix.mul_assoc (Hpk k r), e2]
  rw [← hz]
  simp only [Matrix.mul_assoc]
  abel
end Formalism.FourierDecayAlt.P.SliceLastLevel
