-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition.firstNormal_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:02:21.802134+00:00
-- url     : https://prove2.me/submissions/ee1c8062-65f3-4f21-80fe-46631834addb

import Mathlib
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
import Theorems.hex_78.hex_bf.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_e_X
import Theorems.hex_c0.hex_eb.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_z_X
import Theorems.hex_6c.hex_42.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xplus_dec
import Theorems.hex_6f.hex_80.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xplus_mem
import Theorems.hex_68.hex_ac.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_zz_ne
import Theorems.hex_5b.hex_2a.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_zt_mem
import Theorems.hex_5e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_xplus_le__91428dab2983
import Theorems.hex_5a.hex_31.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_orth_xplus_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_89.hex_a4.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_yliftMemQ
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
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V}
variable (hΛ : Submodule.IsLattice E Λ) (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hz'' : F''.zt = F''.fl.z)
include hΛ hz hz' hz''
namespace Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
theorem _root_.solution (hT : T ≠ 0) (hTh : Th'' Λ F F' F'' β = Hp Λ F F'') (hSc : IsScalar Λ F F' F'' β)
    {ν : S.V} (hν : ν ∈ Xplus F') (he : ∀ a, S.hT (F.fl.e a) ν = 0) (hzν : S.hT F.fl.z ν = 1) :
    ∃ ν₂ ∈ Xplus F'', (∀ a, S.hT (F.fl.e a) ν₂ = 0) ∧ S.hT F.fl.z ν₂ = 1 ∧ ν - ν₂ ∈ Xsp F := by
  have hzz := zz_ne F.fl hT
  set c : E := (S.hT F.fl.z F.fl.z)⁻¹ with hc
  set y : S.V := ν - c • F.fl.z with hy
  have hyU : y ∈ UUE Λ F F' :=
    Submodule.sub_mem _ (xplus_le' hΛ F F' hz' hν)
      (Submodule.smul_mem _ _ (hz ▸ (zt_mem (Λ := Λ) F F').1))
  have hyO : y ∈ orth S (Xplus F) := by
    rw [orth_xplus_iff]
    refine ⟨fun a => ?_, ?_⟩
    · rw [hy, map_sub, map_smul, he a, F.fl.z_orth a, smul_zero, sub_zero]
    · rw [hy, map_sub, map_smul, hzν, smul_eq_mul, hc, inv_mul_cancel₀ hzz, sub_self]
  have hy' : y ∈ Ylift Λ F F' := ⟨hyU, hyO⟩
  have hy'' : y ∈ Ylift Λ F F'' := ⟨PI.UnitaryGroupMassFormula.ScalEquivGen.yliftMemQ hTh hy', hyO⟩
  obtain ⟨α', x', hx', hνe⟩ := xplus_dec F'.fl hν
  have hsg : SgRel F F' y 0 (-c) α' := by
    refine ⟨0, Submodule.zero_mem _, x', hx', ?_⟩
    rw [hz, hz', hy, hνe, neg_smul]
    abel
  have h0 : y - y ∈ Xsp F := by rw [sub_self]; exact Submodule.zero_mem _
  have h0' : (0 : S.V) - β 0 ∈ Xsp F'' := by simp
  obtain ⟨x₂, hx₂, x'', hx'', h3⟩ :=
    (hSc y hy' y hy'' 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _) h0 h0' (-c) α').1 hsg
  rw [hz, hz''] at h3
  refine ⟨α' • F''.fl.z + x'', xplus_mem F''.fl α' hx'', ?_⟩
  have hd : ν - (α' • F''.fl.z + x'') = x₂ := by
    have h4 : ν = (-c) • F.fl.z + x₂ + (α' • F''.fl.z + x'') + c • F.fl.z := by
      rw [← h3, hy]; abel
    rw [h4, neg_smul]; abel
  have hν₂ : α' • F''.fl.z + x'' = ν - x₂ := by rw [← hd]; abel
  refine ⟨fun a => ?_, ?_, hd ▸ hx₂⟩
  · rw [hν₂, map_sub, he a, e_X F.fl a hx₂, sub_zero]
  · rw [hν₂, map_sub, hzν, z_X F.fl hx₂, sub_zero]
end Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
