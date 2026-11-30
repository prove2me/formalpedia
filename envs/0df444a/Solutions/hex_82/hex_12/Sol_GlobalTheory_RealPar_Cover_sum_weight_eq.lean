-- Prove2me | solution 1 for GlobalTheory.RealPar.Cover.sum_weight_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:39:12.900161+00:00
-- url     : https://prove2.me/submissions/8690df1d-50e5-4b89-9e6d-89e9aa116eb4

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Theorems.hex_99.hex_f2.Thm_GlobalTheory_RealPar_Cover_central_scalar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e4.hex_e2.Thm_GlobalTheory_RealPar_TorusWt_flow_eq
import Theorems.hex_29.hex_34.Thm_GlobalTheory_RealPar_TorusWt_torX_eq_sum
import Theorems.hex_9d.hex_5e.Thm_GlobalTheory_RealPar_TorusWt_torX_mem
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Matrix MeasureTheory
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.Cover
variable {p q n : ℕ} {T : GrpData p q}
namespace GlobalTheory.RealPar.Cover
theorem _root_.solution (R : DSRep T) {μ ν : Ix p q → ℚ} {v w : R.HK.V} (hv : IsHW R.HK.act μ v)
    (hw : IsHW R.HK.act ν w) : ∑ a, μ a = ∑ a, ν a := by
  have key : ∀ (θ : ℝ) {μ : Ix p q → ℚ} {v : R.HK.V}, IsHW R.HK.act μ v →
      R.U.π (T.expt (TorusWt.torX fun _ => θ)) (R.ι v) = Complex.exp ((θ * Complex.I) * (∑ a, μ a : ℚ)) • R.ι v := by
    intro θ μ v hv
    apply TorusWt.flow_eq R (TorusWt.torX_mem _)
    have h1 : ∀ a, R.HK.act (Eab a a) v = ((μ a : ℚ) : ℂ) • v := by
      simpa [wtSub, sub_eq_zero] using hv.2.1
    rw [TorusWt.torX_eq_sum, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, h1, smul_smul, ← Finset.sum_smul, ← Finset.mul_sum]
    push_cast
    rfl
  have cen : ∀ (θ : ℝ) x, T.expt (TorusWt.torX fun _ => θ) * x = x * T.expt (TorusWt.torX fun _ => θ) := by
    intro θ x
    refine ext_of (Units.ext ?_) (by simp [mul_comm])
    simp only [map_mul, Units.val_mul, T.expt_cov _ (TorusWt.torX_mem _)]
    refine Commute.exp_left ?_
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
  have inj : ∀ {v : R.HK.V}, v ≠ 0 → R.ι v ≠ 0 := fun h h0 => h (R.ι_inj (by rw [h0, map_zero]))
  by_contra hne
  have hd : ((∑ a, μ a - ∑ a, ν a : ℚ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
  set θ : ℝ := Real.pi / ((∑ a, μ a - ∑ a, ν a : ℚ) : ℝ) with hθ
  have h1 := (central_scalar R (cen θ) (inj hv.1) (key θ hv) (R.ι w)).symm.trans (key θ hw)
  have h2 := smul_left_injective ℂ (inj hw.1) h1
  have h3 : Complex.exp (Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_eq_exp_iff_exp_sub_eq_one] at h2
    rw [← h2]
    congr 1
    have : (Real.pi : ℂ) = θ * ((∑ a, μ a - ∑ a, ν a : ℚ) : ℝ) := by
      exact_mod_cast (div_mul_cancel₀ _ hd).symm
    rw [this]
    generalize ∑ a, μ a = s
    generalize ∑ a, ν a = t
    push_cast
    ring
  rw [Complex.exp_pi_mul_I] at h3
  norm_num at h3
end GlobalTheory.RealPar.Cover
