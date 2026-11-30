-- Prove2me | solution 1 for GlobalTheory.BeProps.b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:36:14.829606+00:00
-- url     : https://prove2.me/submissions/ab24ca60-35d4-4763-ac31-d6ed097d61d8

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Theorems.hex_6c.hex_1b.Thm_GlobalTheory_BeProps_constantCoeff_eq_zero
import Theorems.hex_4e.hex_8b.Thm_GlobalTheory_BeProps_constantCoeff_laAt
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_BeProps_hasSubst_jet
import Theorems.hex_ea.hex_94.Thm_GlobalTheory_BeProps_overWOne_of_cob
import Theorems.hex_b5.hex_8e.Thm_GlobalTheory_BeProps_rename_laAt0
import Theorems.hex_98.hex_0d.Thm_GlobalTheory_BeProps_rename_laAt1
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BeProps
theorem _root_.solution {be : MvPowerSeries (ZMod d) ℂ_[l]} (h : IsBe d be) : product_zeroth_first_parts.B4 l d be := by
  have hbe := constantCoeff_eq_zero h
  have hJ := hasSubst_jet (l := l) (d := d)
  have cX : ∀ v : ZMod d × Fin 2, constantCoeff (X v : MvPowerSeries (ZMod d × Fin 2) ℂ_[l]) = 0 :=
    fun _ => constantCoeff_X _
  have cL : ∀ (c : Bool) (s : ZMod d), constantCoeff (laAt (l := l) (fun r => (c, r)) s) = 0 :=
    fun c s => constantCoeff_laAt _ s
  refine ⟨?_, ?_⟩
  · refine overWOne_of_cob hbe ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h.cob true)
    · intro s; split_ifs <;> simp
    · intro s; simp
    · intro s; split_ifs <;> simp
    · intro s; split_ifs <;> simp [cL]
    · intro s; exact cL false s
    · intro s; split_ifs <;> simp [cL]
    · intro s
      by_cases hs : Even s.val
      · simp only [hs, decide_true, if_true]
        rw [subst_add hJ, subst_X hJ, subst_X hJ, map_add, rename_laAt0, rename_laAt1]
      · simp only [hs, decide_false, if_false, Bool.false_eq_true]
        rw [subst_X hJ, rename_laAt0]
    · intro s
      rw [subst_X hJ, rename_laAt0]
    · intro s
      by_cases hs : Even s.val
      · simp only [hs, decide_true, if_true]
        rw [subst_X hJ, rename_laAt1]
      · simp only [hs, decide_false, if_false, Bool.false_eq_true]
        rw [subst_X hJ, rename_laAt0]
  · refine overWOne_of_cob hbe ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h.cob false)
    · intro s; split_ifs <;> simp
    · intro s; simp
    · intro s; split_ifs <;> simp
    · intro s; split_ifs <;> simp [cL]
    · intro s; exact cL false s
    · intro s; split_ifs <;> simp [cL]
    · intro s
      by_cases hs : Even s.val
      · simp only [hs, decide_true, if_true, Bool.true_eq_false, if_false]
        rw [subst_X hJ, rename_laAt0]
      · simp only [hs, decide_false, if_false, if_true]
        rw [subst_add hJ, subst_X hJ, subst_X hJ, map_add, rename_laAt0, rename_laAt1]
    · intro s
      rw [subst_X hJ, rename_laAt0]
    · intro s
      by_cases hs : Even s.val
      · simp only [hs, decide_true, if_true, Bool.true_eq_false, if_false]
        rw [subst_X hJ, rename_laAt0]
      · simp only [hs, decide_false, if_false, if_true]
        rw [subst_X hJ, rename_laAt1]
end GlobalTheory.BeProps
