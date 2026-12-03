-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.relTransQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:10:04.826756+00:00
-- url     : https://prove2.me/submissions/a8e3c103-d24d-46b6-9c71-58b2d20cb500

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_90.hex_4a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapXQ
import Theorems.hex_26.hex_86.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapOrthXplusQ
import Theorems.hex_31.hex_6c.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_pairTransQ
import Theorems.hex_6d.hex_f3.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_ndOfQ
import Theorems.hex_95.hex_a9.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memThPairsQ
import Theorems.hex_41.hex_3a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_thEqQ
import Theorems.hex_e3.hex_df.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_scalar_factor_eq_one_of_le
import Theorems.hex_76.hex_04.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thEq__Q_9099e00d716d
import Theorems.hex_89.hex_a4.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_yliftMemQ
import Theorems.hex_fc.hex_6e.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_ylift_MemQ_768ef9a7fe5d
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r k g : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hdim : finrank E S.V = k + 2 * r + 1)
    (hF : IsLift Λ F) (hL' : IsLift Λ F') (hG' : Gval F F' ≠ 0) (hL'' : IsLift Λ F'')
    (hG'' : Gval F F'' ≠ 0) (h1 : PI.ScalPairs.ScalRel Λ g k F F' F'')
    (h2 : PI.ScalPairs.ScalRel Λ g k F F'' F''') :
    PI.ScalPairs.ScalRel Λ g k F F' F''' := by
  obtain ⟨β, hP1, hs1, hS1⟩ := h1
  obtain ⟨γ, hP2, hs2, hS2⟩ := h2
  have n' := ndOfQ hΛ hF hL' hG'
  have n'' := ndOfQ hΛ hF hL'' hG''
  have hTh1 := thEqQ hdim n' hs1
  have hTh2 := thEqQ hdim n'' hs2
  have hTh1'' := thEq''Q hΛ hdim n' n'' hs1
  refine ⟨β.trans γ, pairTransQ hP1 hP2, scalar_factor_eq_one_of_le hdim n' ?_, ?_⟩
  · intro x hx
    rw [← hTh1] at hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    rw [memThPairsQ] at hp
    have hq0 : p.2 ∈ Th Λ F F'' F''' γ := by
      rw [hTh2]
      exact hp.1.1.2
    obtain ⟨q, hq, hq1⟩ := Submodule.mem_map.mp hq0
    rw [memThPairsQ] at hq
    change q.1 = p.2 at hq1
    refine Submodule.mem_map.mpr ⟨(p.1, q.2), memThPairsQ.mpr ⟨⟨⟨hp.1.1.1, hq.1.1.2⟩, ?_⟩, ?_⟩, rfl⟩
    · show p.1 - q.2 ∈ Xsp F
      have e : p.1 - q.2 = (p.1 - p.2) + (q.1 - q.2) := by
        rw [hq1]
        abel
      rw [e]
      exact add_mem hp.1.2 hq.1.2
    · show γ (β p.1) - q.2 ∈ Xsp F'''
      have e : γ (β p.1) - q.2 = γ (β p.1 - p.2) + (γ q.1 - q.2) := by
        rw [map_sub, hq1]
        abel
      rw [e]
      exact add_mem (mapXQ hP2.2.1 hp.2) hq.2
  · intro y1 hy1 y3 hy3 y1' hy1' y3' hy3' h13 h31 al al'
    have hy1b : y1 ∈ orth S (Xplus F) := hy1.2
    have hy1'b : y1' ∈ orth S (Xplus F') := hy1'.2
    have hy2 : y1 ∈ Ylift Λ F F'' :=
      Submodule.mem_inf.mpr ⟨yliftMemQ hTh1'' hy1, hy1b⟩
    have hy2' : β y1' ∈ Ylift' Λ F F'' :=
      Submodule.mem_inf.mpr ⟨ylift'MemQ hP1.1.1 hP1.2.1 hTh1'' hy1',
        mapOrthXplusQ hP1.1.1 hP1.2.1 hP1.2.2.1 hy1'b⟩
    have a := hS1 y1 hy1 y1 hy2 y1' hy1' (β y1') hy2' (by simp) (by simp) al al'
    have b := hS2 y1 hy2 y3 hy3 (β y1') hy2' y3' hy3' h13 h31 al al'
    exact a.trans b
end PI.UnitaryGroupMassFormula.ScalEquivGen
