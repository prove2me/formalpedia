-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ClassEpstein_proof_5a6fd3bcb06f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:02.128156+00:00
-- url     : https://prove2.me/submissions/8bd823ab-6c9f-4d9a-a6d2-3402d232e610

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_4f.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassPeriodInvConj
import Definitions.hex_27.hex_71.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassReducedParamsNonemptyPf
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein
import Theorems.hex_dd.hex_82.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_coe_idealLattice_abf511654cdd
import Theorems.hex_80.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_im_ne_zero_c1cb2fd5ebbf
import Theorems.hex_7b.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_epsteinSum_eq_realEisenstein_2c856584c3ea
import Theorems.hex_09.hex_17.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_realEisenstein_negConj_644fc9ca4f32
import Theorems.hex_02.hex_62.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_partialZeta_eq_toReal_6be2dc97b440
import Theorems.hex_5a.hex_4d.Thm_P2M_GroundTheory_Heights__Theta_ClassPeriodInv_exists_inv_eq_conj_69225a47a7a0
import Theorems.hex_f8.hex_26.Thm_P2M_GroundTheory_Heights__Theta_ClassPeriodInv_isLatticeParam_conj_d29d060aaf70
import Theorems.hex_43.hex_02.Thm_P2M_GroundTheory_Heights__Theta_exists_isLatticeParam_fractionalIdeal_75451ce968be
import Theorems.hex_d1.hex_ed.Thm_P2M_GroundTheory_Heights__Theta_projectiveLineClassData_class_sum_3b7d7a5b3ec6
import Theorems.hex_96.hex_f4.Thm_P2M_GroundTheory_Heights__Theta_realEisenstein_nonneg_23a9db672901


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace ClassEpstein
theorem _root_.solution [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K) :
    ClassEpstein.Statement S := by
  intro σ C 𝔟 hC s hs
  subst hC
  have hK : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hσ := exists_im_ne_zero S σ
  obtain ⟨τ, c, hc, himg⟩ := Theta.exists_isLatticeParam_fractionalIdeal hK σ hσ 𝔟
  obtain ⟨w, hw, hinv⟩ := Theta.ClassPeriodInv.exists_inv_eq_conj hK σ hσ 𝔟
  obtain ⟨c', hc', himg'⟩ : Theta.IsLatticeParam
      (σ '' (((𝔟⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : Set K))
      (Theta.negConj τ) := by
    rw [hinv]
    exact Theta.ClassPeriodInv.isLatticeParam_conj ⟨c, hc, himg⟩ hw
  have key := Theta.projectiveLineClassData.class_sum hK σ hσ 𝔟⁻¹ (Theta.negConj τ) c' hc' himg' hs
  have hE : epsteinSum (idealLattice σ 𝔟) s = Theta.realEisenstein τ s :=
    epsteinSum_eq_realEisenstein hc (by rw [coe_idealLattice]; exact himg) s
  have hD : Real.sqrt |(discr K : ℝ)| = Real.sqrt S.d := by
    rw [S.discr_eq]
    push_cast
    rw [abs_neg, Nat.abs_cast]
  rw [realEisenstein_negConj, hD] at key
  have hw0 : (Units.torsionOrder K : ENNReal) ≠ 0 := by
    exact_mod_cast Units.torsionOrder_ne_zero K
  have hsum := (ENNReal.eq_div_iff hw0 (ENNReal.natCast_ne_top _)).mpr key
  have hcl : ClassGroup.mk K 𝔟 = (ClassGroup.mk K 𝔟⁻¹)⁻¹ := by rw [map_inv, inv_inv]
  rw [hcl, partialZeta_eq_toReal]
  erw [hsum]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Theta.realEisenstein_nonneg _ _)), hE]
  ring
end ClassEpstein
end GroundTheory.Heights₂.Heights.ChowlaSelberg
