-- Prove2me | solution 2 for GlobalTheory.TopStep.Model.levelGroup_succ_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:25.566887+00:00
-- url     : https://prove2.me/submissions/949f6c7e-e0e6-41ab-8f83-0ee4015432d9

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_TopStep_Model_not_intAt_inv_q
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_9a.Thm_GlobalTheory_TopStep_levelGroup_lastColumn_congruence
import Theorems.hex_b8.hex_87.Thm_GlobalTheory_TopStep_mem_prinCong
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_TopStep_prinCong_anti
import Theorems.hex_92.hex_3f.Thm_GlobalTheory_TopStep_principalCongruence_le_levelGroup
import Theorems.hex_f8.hex_43.Thm_GlobalTheory_TopStep_qOf_mem
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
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


section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep.Model
section Q
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
end Q
section Depth
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
private lemma exists_prinCong_not_mem_stdAt {c : ℕ} (hc : 0 < c) :
    ∃ g ∈ prinCong N P c,
      ((qOf P : E) ^ (c + 1))⁻¹ • (g.1 (Pi.single (Br.iL hN) 1) - Pi.single (Br.iL hN) 1) ∉ stdAt E N P := by
  have hq : ((qOf P : ℕ) : E) ≠ 0 := qOf_ne_zero
  have hqc : ((qOf P : ℕ) : 𝓞 E) ^ c ∈ P.asIdeal := Ideal.pow_mem_of_mem _ qOf_mem c hc
  have hs : (1 + ((qOf P : ℕ) : 𝓞 E) ^ c) ∉ P.asIdeal := fun h =>
    one_notMem P (by simpa using P.asIdeal.sub_mem h hqc)
  have ht0 : (1 + (qOf P : E) ^ c) ≠ 0 := by
    have : ((1 + qOf P ^ c : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simpa using this
  have hti : IntAt P (1 + (qOf P : E) ^ c) := by
    simpa using IntAt.coe P (1 + ((qOf P : ℕ) : 𝓞 E) ^ c)
  have hinv : IntAt P (1 + (qOf P : E) ^ c)⁻¹ := by
    unfold IntAt
    refine ⟨1, 1 + ((qOf P : ℕ) : 𝓞 E) ^ c, hs, ?_⟩
    simp only [map_add, map_one, map_pow, map_natCast]
    exact mul_inv_cancel₀ ht0
  obtain ⟨g, hg⟩ : ∃ g : GLint E N P, g.1 = sumE hN 1 (Units.mk0 (1 + (qOf P : E) ^ c) ht0) :=
    ⟨⟨sumE hN 1 (Units.mk0 (1 + (qOf P : E) ^ c) ht0), fun x => by
      rw [mem_stdAt_succ hN, mem_stdAt_succ hN, prH_sumE, sumE_last, Units.val_mk0]
      simp only [LinearEquiv.coe_one, id_eq]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => hti.mul h⟩
      have h' := hinv.mul h
      rwa [inv_mul_cancel_left₀ ht0] at h'⟩, rfl⟩
  refine ⟨g, mem_prinCong.2 fun x hx => ?_, fun h => ?_⟩
  · rw [mem_stdAt_succ hN] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [map_smul, map_sub, hg, prH_sumE]
      simp only [LinearEquiv.coe_one, id_eq, sub_self, smul_zero]
      exact zero_mem _
    · rw [Pi.smul_apply, Pi.sub_apply, hg, sumE_last, Units.val_mk0, smul_eq_mul,
        show (1 + (qOf P : E) ^ c) * x (Br.iL hN) - x (Br.iL hN) = (qOf P : E) ^ c * x (Br.iL hN) by ring,
        inv_mul_cancel_left₀ (pow_ne_zero _ hq)]
      exact hx.2
  · have h2 := ((mem_stdAt_succ hN).1 h).2
    rw [Pi.smul_apply, Pi.sub_apply, hg, sumE_last, Units.val_mk0, Pi.single_eq_same, smul_eq_mul,
      mul_one, add_sub_cancel_left, pow_succ, mul_inv, mul_comm ((qOf P : E) ^ c)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hq), mul_one] at h2
    exact not_intAt_inv_q h2
end Depth
section Kernel
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ} {u : Pr.Word}
end Kernel
end GlobalTheory.TopStep.Model
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
namespace GlobalTheory.TopStep.Model
theorem _root_.solution {c : ℕ} (hc : 0 < c) : K1 hN l (c + 1) < K1 hN l c := by
  obtain ⟨g, hg, hg'⟩ := exists_prinCong_not_mem_stdAt (E := E) (P := P) hN hc
  have hle : K1 hN l (c + 1) ≤ K1 hN l c := by
    unfold K1
    exact sup_le_sup_left (prinCong_anti (Nat.le_succ c)) _
  refine lt_of_le_of_ne hle fun e => hg' ?_
  have : g ∈ K1 hN l (c + 1) := by
    rw [e]
    exact principalCongruence_le_levelGroup hN l c hg
  exact levelGroup_lastColumn_congruence hN l (c + 1) this
end GlobalTheory.TopStep.Model
