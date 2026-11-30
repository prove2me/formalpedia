-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.loss_abs_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:20.607066+00:00
-- url     : https://prove2.me/submissions/8a284141-f5df-4dce-9c45-283d6794f725

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_ec.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_finset_prod_list_prod_comm
import Theorems.hex_68.hex_9e.Thm_Formalism_MainNotions_BridgeLemma_list_prod_le_pow_length_local
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_34.hex_20.Thm_Formalism_HermitianLatticeCounting_P_prodMaxInvLeSq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable {ι : Type}
variable [Fintype ι]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (P : Finset ι) (E : List ℕ) (G : ι → ℝ) (Dn : ι → ℕ → ℝ) (X B c1 c2 : ℝ)
    (hB : 1 ≤ B) (hX : 1 ≤ X) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hG : ∀ v, 0 < G v) (hGp : 1 ≤ ∏ v, G v) (hGX : ∏ v, max 1 (G v) ≤ X ^ 2)
    (hD : ∀ l ∈ E, ∀ v, 0 < Dn v l) (hDp : ∀ l ∈ E, 1 ≤ ∏ v, Dn v l)
    (hDX : ∀ l ∈ E, ∏ v, max 1 (Dn v l) ≤ X) :
    ∏ v ∈ P, (B * (max (G v) (G v)⁻¹) ^ c1 * (E.map (fun l => (max (Dn v l) (Dn v l)⁻¹) ^ c2)).prod) ≤
      B ^ Fintype.card ι * (X ^ 4) ^ c1 * ((X ^ 2) ^ c2) ^ E.length := by
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  have hMG0 : ∀ v, 0 ≤ max (G v) (G v)⁻¹ := fun v => le_trans (hG v).le (le_max_left _ _)
  have e1 : B ^ P.card ≤ B ^ Fintype.card ι := pow_le_pow_right₀ hB (Finset.card_le_univ P)
  have e2 : ∏ v ∈ P, (max (G v) (G v)⁻¹) ^ c1 ≤ (X ^ 4) ^ c1 := by
    rw [Real.finsetProd_rpow P _ (fun v _ => hMG0 v)]
    apply Real.rpow_le_rpow (Finset.prod_nonneg (fun v _ => hMG0 v)) _ hc1
    have h := (Formalism.HermitianLatticeCounting.P.prodMaxInvLeSq ι G P hG hGp).1
    simp only [one_div] at h
    refine le_trans h ?_
    calc (∏ v, max 1 (G v)) ^ 2 ≤ (X ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Finset.prod_nonneg (fun v _ => le_trans zero_le_one (le_max_left _ _))) hGX 2
      _ = X ^ 4 := by ring
  have e3 : ∏ v ∈ P, (E.map (fun l => (max (Dn v l) (Dn v l)⁻¹) ^ c2)).prod ≤ ((X ^ 2) ^ c2) ^ E.length := by
    rw [finset_prod_list_prod_comm P E (fun v l => (max (Dn v l) (Dn v l)⁻¹) ^ c2)]
    apply list_prod_le_pow_length_local
    · intro l hl
      exact Finset.prod_nonneg (fun v _ => Real.rpow_nonneg (le_trans (hD l hl v).le (le_max_left _ _)) _)
    · intro l hl
      have hM0 : ∀ v, 0 ≤ max (Dn v l) (Dn v l)⁻¹ := fun v => le_trans (hD l hl v).le (le_max_left _ _)
      rw [Real.finsetProd_rpow P _ (fun v _ => hM0 v)]
      apply Real.rpow_le_rpow (Finset.prod_nonneg (fun v _ => hM0 v)) _ hc2
      have h := (Formalism.HermitianLatticeCounting.P.prodMaxInvLeSq ι (fun v => Dn v l) P (hD l hl) (hDp l hl)).1
      simp only [one_div] at h
      exact le_trans h (pow_le_pow_left₀
        (Finset.prod_nonneg (fun v _ => le_trans zero_le_one (le_max_left _ _))) (hDX l hl) 2)
  have p1 : 0 ≤ ∏ v ∈ P, (max (G v) (G v)⁻¹) ^ c1 := Finset.prod_nonneg (fun v _ => Real.rpow_nonneg (hMG0 v) _)
  have p2 : 0 ≤ B ^ Fintype.card ι := by positivity
  have p5 : 0 ≤ (X ^ 4) ^ c1 := by positivity
  have p6 : 0 ≤ ∏ v ∈ P, (E.map (fun l => (max (Dn v l) (Dn v l)⁻¹) ^ c2)).prod :=
    Finset.prod_nonneg (fun v _ => List.prod_nonneg (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact Real.rpow_nonneg (le_trans (hD l hl v).le (le_max_left _ _)) _))
  exact mul_le_mul (mul_le_mul e1 e2 p1 p2) e3 p6 (mul_nonneg p2 p5)
end Formalism.MainNotions.BridgeLemma
