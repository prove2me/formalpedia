-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_prodAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:36.998466+00:00
-- url     : https://prove2.me/submissions/14887308-ae77-40d4-985e-8c6998d3f594

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_cc.hex_7a.Thm_Formalism_FourierDecayAlt_P_Sz5_E_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_86.hex_03.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_E_le
import Theorems.hex_8f.hex_b3.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_Gam_le
import Theorems.hex_2a.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_ratio_le
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cu C0 : ℝ} (F : TfFacts D large₂ C' Cl Cu C0)
    (hA : UnitaryVolumeMass.cTvA D) (u : D.what₂.Word) : ∏ τ, |Tcrit D u τ / Tr D u| ≤ C0 * Real.exp 9 := by
  have hk1 : 1 ≤ D.R.k := le_trans (by norm_num) (five_le_k D)
  have hC0 := F.hC0
  by_contra hlt
  have hlt := not_le.1 hlt
  have hpos : 0 ≤ C0 * Real.exp 9 := by positivity
  have h1 : (C0 * Real.exp 9) ^ D.R.k < (∏ τ, |Tcrit D u τ / Tr D u|) ^ D.R.k :=
    pow_lt_pow_left₀ hlt hpos (by omega)
  have h2 : (∏ τ, |Tcrit D u τ / Tr D u|) ^ D.R.k = ∏ τ, (Tcrit D u τ / Tr D u) ^ D.R.k := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun τ _ => D.R.k_even.pow_abs _)
  have h3 := (hA u).1
  have h4 := F.ratio_le u
  have h5 := F.Gam_le u
  have h6 := F.E_le
  set E := (D.R.f : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - D.R.k) with hE
  set Pk := ∏ τ, (Tcrit D u τ / Tr D u) ^ D.R.k with hPk
  have h7 : Pk ≤ Real.exp E * (C0 * Real.exp ((D.R.k : ℝ) / 4)) := by
    have : Real.exp (-E) * Pk ≤ C0 * Real.exp ((D.R.k : ℝ) / 4) := by
      refine le_trans h3 (le_trans h4 ?_)
      exact mul_le_mul_of_nonneg_left h5 (by linarith)
    have h8 : Pk = Real.exp E * (Real.exp (-E) * Pk) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h8]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have h9 : Real.exp E * (C0 * Real.exp ((D.R.k : ℝ) / 4)) ≤ (C0 * Real.exp 9) ^ D.R.k := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have a1 : C0 ≤ C0 ^ D.R.k := le_self_pow₀ hC0 (by omega)
    have a2 : Real.exp E * Real.exp ((D.R.k : ℝ) / 4) ≤ Real.exp ((D.R.k : ℝ) * 9) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : (1 : ℝ) ≤ D.R.k := by exact_mod_cast hk1
      linarith
    calc Real.exp E * (C0 * Real.exp ((D.R.k : ℝ) / 4)) = C0 * (Real.exp E * Real.exp ((D.R.k : ℝ) / 4)) := by ring
      _ ≤ C0 ^ D.R.k * Real.exp ((D.R.k : ℝ) * 9) :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
  rw [h2] at h1
  linarith
end Formalism.MainNotions.BridgeLemma
