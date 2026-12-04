-- Prove2me | solution 1 for GlobalTheory.JetPoint.point_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:30.179564+00:00
-- url     : https://prove2.me/submissions/9b2b410b-94c9-498f-832f-317287e55073

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Theorems.hex_0f.hex_e8.Thm_GlobalTheory_JetPoint_mem_range_iff
import Theorems.hex_30.hex_48.Thm_GlobalTheory_JetPoint_substAdj_int
import Theorems.hex_19.hex_5f.Thm_GlobalTheory_JetPoint_sharp_int
import Theorems.hex_a1.hex_b7.Thm_GlobalTheory_JetPoint_blockAct_substAdj
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_JetPoint_substAdj_blockAct
import Theorems.hex_c9.hex_41.Thm_GlobalTheory_JetPoint_map_blockAct
import Theorems.hex_b9.hex_67.Thm_GlobalTheory_JetPoint_map_sharp
import Theorems.hex_a6.hex_10.Thm_GlobalTheory_JetPoint_blockAct_sharp
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3c.hex_66.Thm_Formalism_L2_Col_map_blockAct
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetPoint
theorem _root_.solution (v : Valuation L Γ) (σ : K →+* L) (hab : a ≤ b) (e s' : ι → ℤ) (n : ι → ℕ)
    (hn : ∀ τ, (n τ : ℤ) = e τ + s' τ) (B : ι → GL (Fin a) K) (BW : ι → GL (Fin b) K)
    (ap : ι → Matrix (Fin a) (Fin b) L)
    (hA : ∀ τ i j, v (((((B τ)⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map σ * ap τ *
      (BW τ : Matrix (Fin b) (Fin b) K).map σ) i j) ≤ 1)
    (F : Pol K ι a) (hF : ∀ m, v (σ (((∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ e τ) •
      blockAct K (fun τ => (B τ : Matrix (Fin a) (Fin a) K)) F).coeff m)) ≤ 1) :
    ∃ Z : Pol L ι b, (∀ m, v (Z.coeff m) ≤ 1) ∧
      blockAct L (fun τ => (BW τ : Matrix (Fin b) (Fin b) K).map σ) (substAdj hab ap (map σ (sharp n F))) =
        σ (∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ s' τ) • Z := by
  refine ⟨_, (mem_range_iff v _).mp (substAdj_int v hab _ hA (sharp_int v n ((mem_range_iff v (map σ
    ((∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ e τ) •
      blockAct K (fun τ => (B τ : Matrix (Fin a) (Fin a) K)) F))).mpr fun m => by rw [coeff_map]; exact hF m))), ?_⟩
  have h1 : (fun τ => ap τ * (BW τ : Matrix (Fin b) (Fin b) K).map σ) = fun τ =>
      (B τ : Matrix (Fin a) (Fin a) K).map σ * ((((B τ)⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map σ * ap τ *
      (BW τ : Matrix (Fin b) (Fin b) K).map σ) := by
    funext τ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ σ.map_zero σ.map_one,
      Matrix.one_mul]
  have h2 : (∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ n τ) =
      (∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ s' τ) * ∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ e τ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← zpow_add₀ (B τ).det_ne_zero, add_comm, ← hn τ, zpow_natCast]
  rw [blockAct_substAdj, h1, ← substAdj_blockAct, ← map_blockAct, blockAct_sharp, h2, ← map_smul, ← map_sharp]
  congr 1
  simp only [sharp, smul_eq_C_mul, map_mul, map_C]
  ring
end GlobalTheory.JetPoint
