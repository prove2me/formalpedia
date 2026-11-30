-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.log_absNorm_bbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:49:35.37814+00:00
-- url     : https://prove2.me/submissions/8b036fec-8d5b-463c-b990-fae5f7597100

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Theorems.hex_eb.hex_5d.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_bb_ne_bot
import Theorems.hex_4d.hex_63.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_absNorm_smul
import Theorems.hex_67.hex_a8.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_discr_K
import Theorems.hex_ea.hex_d2.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_finrank_K
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
namespace Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
theorem _root_.solution (D : D7) :
    Real.log (Ideal.absNorm (D.host.conj • D.host.𝔟)) / (Module.finrank ℚ D.host.E : ℝ) =
      (Real.log D.host.rdE - Real.log (D.host.d : ℝ) / 2) / 2 := by
  have h1 : differentIdeal (𝓞 D.host.K) (𝓞 D.host.E) = D.host.𝔟 * (D.host.conj • D.host.𝔟) := D.host.𝔟_spec.1
  have h2 := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow D.host.K (𝓞 D.host.K) D.host.E (𝓞 D.host.E)
  rw [h1, map_mul, absNorm_smul, discr_K] at h2
  have ht : Module.finrank ℚ D.host.K * Module.finrank D.host.K D.host.E = Module.finrank ℚ D.host.E :=
    Module.finrank_mul_finrank ℚ D.host.K D.host.E
  rw [finrank_K] at ht
  have hE : (0 : ℝ) < (Module.finrank ℚ D.host.E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hN : (0 : ℝ) < (Ideal.absNorm D.host.𝔟 : ℝ) := by
    have : Ideal.absNorm D.host.𝔟 ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact bb_ne_bot D
    exact_mod_cast Nat.pos_of_ne_zero this
  have hd : (0 : ℝ) < (D.host.d : ℝ) := by exact_mod_cast D.host.hyp.2.1.pos
  have h3 : |(discr D.host.E : ℝ)| = (Ideal.absNorm D.host.𝔟 : ℝ) * (Ideal.absNorm D.host.𝔟 : ℝ) *
      (D.host.d : ℝ) ^ Module.finrank D.host.K D.host.E := by
    have : ((discr D.host.E).natAbs : ℝ) = |(discr D.host.E : ℝ)| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [← this, h2]
    simp
  rw [absNorm_smul]
  unfold Host.rdE
  rw [Real.log_rpow (by rw [h3]; positivity), h3, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hN.ne' hN.ne', Real.log_pow, ← ht]
  push_cast
  have hKE : (0 : ℝ) < (Module.finrank D.host.K D.host.E : ℝ) := by
    rw [← ht] at hE; push_cast at hE; linarith
  field_simp
  ring
end Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
