-- Prove2me | solution 2 for GlobalTheory.GLm.ResInd.conj_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:55:34.748584+00:00
-- url     : https://prove2.me/submissions/f6f09f8c-0014-4969-9b5a-e837155dabff

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Theorems.hex_c3.hex_07.Thm_GlobalTheory_GLm_ResInd_coe_toG
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution (a b n : ℕ) (hn : n = a + b) (p z : Gn g n) (hp : InPar a (p : Mt g n)) :
    (InPar a ((p⁻¹ * z * p : Gn g n) : Mt g n) ↔ InPar a (z : Mt g n)) ∧
    (InPar a (z : Mt g n) →
      toG (tl a ((p⁻¹ * z * p : Gn g n) : Mt g n)) =
        (toG (tl a (p : Mt g n)))⁻¹ * toG (tl a (z : Mt g n)) * toG (tl a (p : Mt g n)) ∧
      toG (br a b ((p⁻¹ * z * p : Gn g n) : Mt g n)) =
        (toG (br a b (p : Mt g n)))⁻¹ * toG (br a b (z : Mt g n)) * toG (br a b (p : Mt g n))) := by
  obtain ⟨⟨Q, hQ⟩, -, hU, hM, -, -⟩ := GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g a b n hn
  have hpQ : p ∈ Q := (hQ p).2 hp
  have hpi : InPar a ((p⁻¹ : Gn g n) : Mt g n) := (hQ _).1 (Q.inv_mem hpQ)
  have h1Q : InPar a (1 : Mt g n) := by
    have := (hQ 1).1 Q.one_mem
    rwa [Units.val_one] at this
  have hmem : InPar a ((p⁻¹ * z * p : Gn g n) : Mt g n) ↔ InPar a (z : Mt g n) := by
    rw [← hQ, ← hQ, Q.mul_mem_cancel_right hpQ, Q.mul_mem_cancel_left (Q.inv_mem hpQ)]
  refine ⟨hmem, fun hz => ?_⟩
  have hc : InPar a ((p⁻¹ * z : Gn g n) : Mt g n) := by
    have := Q.mul_mem (Q.inv_mem hpQ) ((hQ z).2 hz)
    exact (hQ _).1 this
  have e1 : ((p⁻¹ * z * p : Gn g n) : Mt g n) = ((p⁻¹ : Gn g n) : Mt g n) * (z : Mt g n) * (p : Mt g n) := by
    simp only [Units.val_mul]
  have e2 : ((p⁻¹ : Gn g n) : Mt g n) * (p : Mt g n) = 1 := Units.inv_mul p
  have hq := hU _ (hmem.2 hz)
  obtain ⟨hup, hup'⟩ := hU p hp
  obtain ⟨huz, huz'⟩ := hU z hz
  have hprod := hM _ _ hpi hp
  rw [e2] at hprod
  have hone := hM _ _ h1Q hp
  rw [one_mul] at hone
  have htl1 : tl a (1 : Mt g n) = 1 :=
    hup.mul_right_cancel (by rw [one_mul]; exact hone.1.symm)
  have hbr1 : br a b (1 : Mt g n) = 1 :=
    hup'.mul_right_cancel (by rw [one_mul]; exact hone.2.symm)
  have hinvt : tl a ((p⁻¹ : Gn g n) : Mt g n) = ((toG (tl a (p : Mt g n)))⁻¹ : Gn g a) := by
    calc tl a ((p⁻¹ : Gn g n) : Mt g n)
        = tl a ((p⁻¹ : Gn g n) : Mt g n) * (((toG (tl a (p : Mt g n)) : Gn g a) : Mt g a) *
            (((toG (tl a (p : Mt g n)))⁻¹ : Gn g a) : Mt g a)) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, coe_toG hup, ← hprod.1, htl1, one_mul]
  have hinvb : br a b ((p⁻¹ : Gn g n) : Mt g n) = ((toG (br a b (p : Mt g n)))⁻¹ : Gn g b) := by
    calc br a b ((p⁻¹ : Gn g n) : Mt g n)
        = br a b ((p⁻¹ : Gn g n) : Mt g n) * (((toG (br a b (p : Mt g n)) : Gn g b) : Mt g b) *
            (((toG (br a b (p : Mt g n)))⁻¹ : Gn g b) : Mt g b)) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, coe_toG hup', ← hprod.2, hbr1, one_mul]
  have hc2 := hM _ _ hc hp
  have hc1 := hM _ _ hpi hz
  have e3 : ((p⁻¹ * z : Gn g n) : Mt g n) = ((p⁻¹ : Gn g n) : Mt g n) * (z : Mt g n) := Units.val_mul _ _
  rw [e3] at hc2
  constructor
  · apply Units.ext
    rw [coe_toG hq.1, e1, hc2.1, hc1.1]
    simp only [Units.val_mul]
    rw [coe_toG huz, coe_toG hup, ← hinvt]
  · apply Units.ext
    rw [coe_toG hq.2, e1, hc2.2, hc1.2]
    simp only [Units.val_mul]
    rw [coe_toG huz', coe_toG hup', ← hinvb]
end GlobalTheory.GLm.ResInd
