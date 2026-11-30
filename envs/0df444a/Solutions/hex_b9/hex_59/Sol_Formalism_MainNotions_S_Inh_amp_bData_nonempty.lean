-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_bData_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:30.340758+00:00
-- url     : https://prove2.me/submissions/34ced4a4-5a1c-40e4-a517-5059cbeb2d55

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_f4.hex_94.Thm_Formalism_MainNotions_S_Inh_amp_isHCParam_lamSH
import Theorems.hex_27.hex_c6.Thm_Formalism_MainNotions_S_Inh_amp_z_exists
import Theorems.hex_2f.hex_73.Thm_Formalism_MainNotions_S_Inh_amp_locBessel_exists_of
import Theorems.hex_a1.hex_05.Thm_Formalism_MainNotions_S_Inh_amp_bData_nonempty_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (Ch Cg : ℝ) (T T' : ℕ) (b : ℝ) (u u' : D.what₂.Tau → Fin D.R.k → ℝ)
    (H : amp_HRepD D) (hS : Formalism.QuantumDeterminants.SectionExists) (hN : amp_HNumB D Ch Cg T T' b u u') :
    Nonempty (BData D Ch Cg T T' b 0) := by
  obtain ⟨hN, hT1, hT2⟩ := hN
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hTpos : ∀ n : ℕ, 1 ≤ (n : ℝ) * kaRe D ^ (2 * D.R.rS) → 0 < (n : ℝ) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num at hn
    · exact_mod_cast h
  have hTp := hTpos T hT1
  have hTp' := hTpos T' hT2
  obtain ⟨z, hzW, hzT⟩ := amp_z_exists D.R.k D.R.rS T hTp.le
  obtain ⟨z', hzW', hzT'⟩ := amp_z_exists D.R.k D.R.rS T' hTp'.le
  have hz0 : 0 < Tz D.R.k D.R.rS z := by rw [hzT]; exact hTp
  have hz0' : 0 < Tz D.R.k D.R.rS z' := by rw [hzT']; exact hTp'
  obtain ⟨μsec, hsec⟩ := hS D.R.k D.R.rS z z' hk1 hzW hzW' hz0 hz0'
  apply amp_bData_nonempty_of
  intro v
  obtain ⟨hu, hu', hSv⟩ := hN v
  have hka : 0 < kaRe D := hSv.2.2.2.1
  have hlam := amp_isHCParam_lamSH D.R (D.hc v)
  obtain ⟨L, hLε, hLlam, hLz, hLz', hLu, hLu', hLc, hLκ⟩ := amp_locBessel_exists_of (epsSH D.R)
    (lamSH D.R (D.hc v)) z z' (u v) (u' v) (cOfDpsi ((kaRe D : ℝ) : ℂ)) 1 hlam ⟨hzW, hz0⟩ ⟨hzW', hz0'⟩
    (H.1 _ hlam) (H.2.1 z _ hzW hz0 hu) (H.2.1 z' _ hzW' hz0' hu') (H.2.2 z hzW hz0) (H.2.2 z' hzW' hz0')
  have hdiv : kaRe D / kaRe D = 1 := div_self hka.ne'
  refine ⟨L, ⟨hk1, hLε, hLc, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, μsec, ?_⟩
  · rw [hLκ]; exact one_pos
  · rw [hLκ]; exact ENNReal.one_ne_top
  · rw [hLu, hLu', hLz, hLz', hLε, hzT, hzT', hdiv]; simpa using hSv
  · rw [hLz, hzT]; exact hT1
  · rw [hLz', hzT']; exact hT2
  · rw [hLlam]; simp [l1]
  · rw [hLz, hzT]
  · rw [hLz', hzT']
  · rw [hLz, hLz']; exact hsec
end Formalism.MainNotions.S.Inh
