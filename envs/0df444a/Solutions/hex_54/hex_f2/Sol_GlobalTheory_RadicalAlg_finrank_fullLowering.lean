-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.finrank_fullLowering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:16.391422+00:00
-- url     : https://prove2.me/submissions/4d63185c-c780-453d-a9b2-5163a7342296

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_18.hex_14.Thm_GlobalTheory_RadicalAlg_mem_mapsInto
import Theorems.hex_cf.hex_60.Thm_GlobalTheory_RadicalAlg_finrank_inf_mapsInto
import Theorems.hex_69.hex_e7.Thm_GlobalTheory_RadicalAlg_finrank_inf_flag
import Theorems.hex_2a.hex_ae.Thm_GlobalTheory_RadicalAlg_finrank_perp
import Theorems.hex_44.hex_e4.Thm_GlobalTheory_RadicalAlg_perp_anti
import Theorems.hex_17.hex_5d.Thm_GlobalTheory_RadicalAlg_finrank_last
import Theorems.hex_5c.hex_d1.Thm_GlobalTheory_RadicalAlg_lowering_mapsInto
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_0c.Thm_GlobalTheory_sq_sum_eq_sum_sq_add_two_mul_sum_lt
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
variable {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
variable {ε W} {j : Fin a → ℕ}
namespace GlobalTheory.RadicalAlg
theorem _root_.solution (h : IsIsoFlag ε j W) : Module.finrank ℂ (fullLowering ε W) = dimN n j := by
  have hl := finrank_last h
  have hle : W (Fin.last a) ≤ perp ε (W (Fin.last a)) := fun y hy x hx => h.2.2.2 x hx y hy
  have hp := finrank_perp ε (W (Fin.last a))
  have hn : 2 * ∑ i, j i ≤ n := by
    have := Submodule.finrank_mono hle
    omega
  have hb : ∀ y ∈ (⊥ : Submodule ℂ (Fin n → ℂ)), ∀ T : Submodule ℂ (Fin n → ℂ), y ∈ T :=
    fun y hy T => bot_le (a := T) hy
  have e1 := finrank_inf_flag a W ⊤ h.2.1 le_top (by
    intro X _ y hy
    rw [h.1, Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact Submodule.zero_mem _)
  have k1 : mapsInto (W (Fin.last a)) ⊥ ≤ ⊤ ⊓ ⨅ i : Fin a, mapsInto (W i.succ) (W i.castSucc) :=
    le_inf le_top (le_iInf fun i X hX y hy => hb _ (mem_mapsInto.mp hX y (h.2.1 (Fin.le_last _) hy)) _)
  have e2 := finrank_inf_mapsInto (⊤ ⊓ ⨅ i : Fin a, mapsInto (W i.succ) (W i.castSucc)) _ _ hle k1
    (fun X hX => lowering_mapsInto h ((Submodule.mem_iInf _).mp hX.2) _)
  have e3 := finrank_inf_flag a (fun k => perp ε (W k.rev)) (lowering ε W)
    (fun i k hik => perp_anti ε (h.2.1 (Fin.rev_le_rev.mpr hik)))
    (by
      rw [Fin.rev_zero]
      exact le_inf (fun X hX => k1 fun y hy => mem_mapsInto.mp hX y (hle hy))
        fun X hX y hy => hb _ (mem_mapsInto.mp hX y hy) _)
    (by
      rw [Fin.rev_zero]
      exact fun X hX y hy => hle (hX.2 y hy))
  have hp' : ∀ k, (Module.finrank ℂ (perp ε (W k)) : ℤ) = n - Module.finrank ℂ (W k) := fun k => by
    have := finrank_perp ε (W k)
    omega
  have hs : ∀ i : Fin a, (Module.finrank ℂ (W i.succ) : ℤ) = Module.finrank ℂ (W i.castSucc) + j i :=
    fun i => by rw [h.2.2.1 i]; push_cast; rfl
  have e3' : (Module.finrank ℂ (fullLowering ε W) : ℤ) = Module.finrank ℂ (lowering ε W) -
      ∑ i : Fin a, (j i : ℤ) * (Module.finrank ℂ (W i.castSucc) + j i) := by
    refine e3.trans ?_
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    rw [Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, hp', hp', hs, Module.finrank_fin_fun]
    ring
  have e2' : (Module.finrank ℂ (lowering ε W) : ℤ) = _ := e2
  rw [e1, finrank_top, Module.finrank_linearMap, hp', hl] at e2'
  simp only [hs, Module.finrank_fin_fun] at e2'
  have hsum : ∑ i : Fin a, ((Module.finrank ℂ (W i.castSucc) : ℤ) + j i - Module.finrank ℂ (W i.castSucc)) *
      ((n : ℤ) - Module.finrank ℂ (W i.castSucc)) +
      ∑ i : Fin a, (j i : ℤ) * (Module.finrank ℂ (W i.castSucc) + j i) =
      n * ∑ i, (j i : ℤ) + ∑ i, (j i : ℤ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq := GlobalTheory.sq_sum_eq_sum_sq_add_two_mul_sum_lt a fun i => (j i : ℤ)
  have hd : (dimN n j : ℤ) = 4 * (∑ i, ∑ k, if i < k then (j i : ℤ) * j k else 0) +
      2 * (∑ i, (j i : ℤ)) * (n - 2 * ∑ i, (j i : ℤ)) + ∑ i, (j i : ℤ) ^ 2 := by
    simp only [dimN, Finset.sum_filter]
    push_cast [Nat.cast_sub hn]
    rfl
  push_cast at e2'
  have : (Module.finrank ℂ (fullLowering ε W) : ℤ) = dimN n j := by
    rw [e3', e2', hd]
    linear_combination -hsum + 2 * hsq
  exact_mod_cast this
end GlobalTheory.RadicalAlg
