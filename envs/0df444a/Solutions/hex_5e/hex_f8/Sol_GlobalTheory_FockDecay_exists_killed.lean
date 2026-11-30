-- Prove2me | solution 1 for GlobalTheory.FockDecay.exists_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:04.696846+00:00
-- url     : https://prove2.me/submissions/79d4b639-5570-4675-bf5b-1e61a235bd09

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
import Theorems.hex_57.hex_96.Thm_GlobalTheory_FockDecay_matG_mul_inv
import Theorems.hex_8a.hex_1b.Thm_GlobalTheory_FockDecay_pi_one
import Theorems.hex_43.hex_2b.Thm_GlobalTheory_FockDecay_covariance
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_FockDecay_act_lower
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_99.hex_0d.Thm_GlobalTheory_FockDegree_Om_Kset_homog
import Theorems.hex_e1.hex_0b.Thm_GlobalTheory_FockDegree_one_mem_Kset
import Theorems.hex_4f.hex_4f.Thm_GlobalTheory_FockKFin_emb_mem_Kset
import Theorems.hex_c6.hex_c6.Thm_GlobalTheory_FockKFin_one_mem_Kset
import Theorems.hex_7a.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockSingularValues_fockAct1_lower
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
theorem _root_.solution (F : FockData T0 T1 T2) {k : T1.G} (hk : k ∈ T1.Kset) {Φ : Pol p q n 0}
    (h : KilledByPMinus Φ) : ∃ Q, F.π (k, 1) (F.ι Φ) = F.ι Q ∧ KilledByPMinus Q := by
  have hQ : F.π (k, 1) (F.ι Φ) ∈ LinearMap.range F.ι := by
    rw [← MvPolynomial.sum_homogeneousComponent Φ, map_sum, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    obtain ⟨Q, -, e⟩ := GlobalTheory.FockDegree.Om_Kset_homog p q n 0 T0 T1 T2 F _
      (GlobalTheory.FockKFin.emb_mem_Kset F hk (GlobalTheory.FockKFin.one_mem_Kset T2)) d _
      (MvPolynomial.homogeneousComponent_mem d Φ)
    exact ⟨Q, e.symm⟩
  obtain ⟨Q, hQ⟩ := hQ
  refine ⟨Q, hQ.symm, fun a b => ?_⟩
  set E : Mat p q := Eab (Sum.inr b) (Sum.inl a) with hE
  have hE' : E = Matrix.fromBlocks 0 0 (Matrix.single b a 1) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hE, Eab, Matrix.single_apply]
  obtain ⟨U, -, V, -, h1⟩ := exists_blocks T1 hk
  obtain ⟨U', -, V', -, h2⟩ := exists_blocks T1 ((Ksub T1).inv_mem hk)
  have h3 : fockAct1 p q n 0 (matG T1 k⁻¹ * E * matG T1 k) Φ = 0 := by
    rw [h1, h2, hE']
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact act_lower h _
  have h4 := covariance F k (matG T1 k⁻¹ * E * matG T1 k) Φ (fockAct1 p q n 0 E Q)
  have h5 := covariance F 1 E Q (fockAct1 p q n 0 E Q)
  have h6 : matG T1 k * (matG T1 k⁻¹ * E * matG T1 k) * matG T1 k⁻¹ = E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matG_mul_inv, Matrix.one_mul, Matrix.mul_assoc, matG_mul_inv,
      Matrix.mul_one]
  rw [h3, map_zero, map_zero, inner_zero_right, h6, ← hQ] at h4
  rw [inv_one, matG_one, Matrix.one_mul, Matrix.mul_one, pi_one, pi_one, ← h4, inner_self_eq_zero] at h5
  have h7 := F.ι_inj (h5.trans (map_zero _).symm)
  rwa [hE, fockAct1_lower, neg_eq_zero] at h7
end GlobalTheory.FockDecay
