-- Prove2me | solution 1 for GlobalTheory.FockDecay.harmonicDecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:02:27.885136+00:00
-- url     : https://prove2.me/submissions/bfdc4cf5-f7f4-4899-89f3-9338ee424080

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DilMonomial
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembers
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Theorems.hex_02.hex_61.Thm_GlobalTheory_FockDecay_killed_dil
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_FockDecay_norm_dil_le
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_FockDecay_exp_sum_logCosh
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_FockDecay_exists_conj_diagP
import Theorems.hex_57.hex_96.Thm_GlobalTheory_FockDecay_matG_mul_inv
import Theorems.hex_f4.hex_99.Thm_GlobalTheory_FockDecay_expt_conj
import Theorems.hex_b7.hex_26.Thm_GlobalTheory_FockDecay_pi_mul
import Theorems.hex_58.hex_da.Thm_GlobalTheory_FockDecay_norm_pi
import Theorems.hex_41.hex_96.Thm_GlobalTheory_FockDecay_inner_pi
import Theorems.hex_5e.hex_f8.Thm_GlobalTheory_FockDecay_exists_killed
import Theorems.hex_3d.hex_09.Thm_GlobalTheory_FockDecay_inner_flow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_FockAlg_isFockIsometry_of_fockData
import Theorems.hex_51.hex_98.Thm_GlobalTheory_FockDecay_diagonalElement_mem
import Theorems.hex_e0.hex_af.Thm_GlobalTheory_FockDecay_dil_dil_neg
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
open GlobalTheory GlobalTheory.FockDecay
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.FockAlg GlobalTheory.RealPar GlobalTheory.IndefiniteRowSideFullHecke.FockSingularValues Matrix
variable {p q n : ℕ} {T0 : GrpData (p * n + q * 0) (p * 0 + q * n)} {T1 : GrpData p q} {T2 : GrpData n 0}
namespace GlobalTheory.FockDecay
theorem _root_.solution : HarmonicDecay := by
  intro p q n T0 T1 T2 F X hX Φ₁ Φ₂ h₁ h₂
  obtain ⟨σ, hσ, hs, k, hk, hXk⟩ := exists_conj_diagP T1 hX
  have hk' : k⁻¹ ∈ T1.Kset := (Ksub T1).inv_mem hk
  obtain ⟨Q₁, e₁, k₁⟩ := exists_killed F hk' h₁
  obtain ⟨Q₂, e₂, k₂⟩ := exists_killed F hk' h₂
  have hX' : matG T1 k * diagP p q σ * matG T1 k⁻¹ = X := by
    rw [← hXk, Matrix.mul_assoc, matG_mul_inv, Matrix.mul_one]
  have hg : k⁻¹ * T1.expt X = T1.expt (diagP p q σ) * k⁻¹ := by
    have := expt_conj T1 k (diagonalElement_mem p q σ).1
    rw [hX'] at this
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← this, mul_inv_cancel_right]
  have hc : coef F X Φ₁ Φ₂ = inner ℂ (F.ι Q₂) (F.ι (dil n (-logCosh σ 1) Q₁)) := by
    rw [coef, ← inner_pi F k⁻¹, ← pi_mul, hg, pi_mul, e₁, e₂,
      ← inner_flow F σ hσ (killed_dil _ k₁) k₂, dil_dil_neg]
  have hn := norm_dil_le (isFockIsometry_of_fockData F) (logCosh σ 1)
    (fun a => Real.log_nonneg (Real.one_le_cosh _)) Q₁
  have hp := exp_sum_logCosh (n := n) σ hσ
  simp only [logCosh, one_mul] at hn
  rw [hp, ← e₁, norm_pi] at hn
  simp only [hs] at hn
  rw [hc, mul_comm]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [← e₂, norm_pi]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
end GlobalTheory.FockDecay
