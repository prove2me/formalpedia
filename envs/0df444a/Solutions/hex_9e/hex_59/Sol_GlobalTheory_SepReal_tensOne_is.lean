-- Prove2me | solution 1 for GlobalTheory.SepReal.tensOne_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:19:45.843271+00:00
-- url     : https://prove2.me/submissions/8dbce809-c263-4871-b4f1-90e7b7536815

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Theorems.hex_e8.hex_c1.Thm_GlobalTheory_SepReal_smV_chi
import Theorems.hex_e8.hex_a0.Thm_GlobalTheory_SepReal_dR_chi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_54.hex_45.Thm_GlobalTheory_Survey_MatrixExponentialEntries_isDS_chi
import Theorems.hex_38.hex_79.Thm_GlobalTheory_Survey_MatrixExponentialEntries_norm_entry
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
attribute [instance] TensDat.nK TensDat.iK
open scoped ContDiff
open GlobalTheory.Survey.MatrixExponentialEntries (chi)
namespace GlobalTheory.SepReal
theorem _root_.solution (ε : Fin 1 → Bool) (m : ℤ) : (tensOne ε m).Is ε (fun _ => (m : ℝ)) (chi m) := by
  have hne : ∀ g ∈ UJset ε, g 0 0 ≠ 0 := fun g hg h0 => by
    have := GlobalTheory.Survey.MatrixExponentialEntries.norm_entry (ε := ε) hg
    simp [h0] at this
  have hinv : ∀ g : Mat 1, g⁻¹ 0 0 = (g 0 0)⁻¹ := fun g => by
    simp [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_fin_one]
  refine ⟨fun s => ?_, fun s => ?_, fun _ _ _ _ => smV_chi _ _ _, fun _ _ _ => smV_chi _ _ _, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun s g hg y _ c => ?_, fun s g hg x _ => ?_, fun s X _ y _ c => ?_, fun x _ => ?_, fun s y x _ _ => ?_⟩
  · have : ((fun _ => (m : ℝ)) - Pi.single s 1 : Fin 1 → ℝ) = fun _ => (((m - 1 : ℤ)) : ℝ) := by
      funext a; obtain rfl : a = s := Subsingleton.elim _ _; simp
    rw [this]
    exact GlobalTheory.Survey.MatrixExponentialEntries.isDS_chi ε (m - 1)
  · simp only [tensOne]; split_ifs <;> simp
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    show (g 0 0) ^ (m - 1) * (show ℂ from y) = ∑ d, g⁻¹ d 0 • chi m g (show ℂ from y)
    generalize (show ℂ from y) = z
    simp [tensOne, chi, hinv, zpow_sub₀ (hne g hg)]
    ring
  · show _ = (g 0 0) ^ (m - 1) * x 0
    simp [tensOne, chi, hinv, zpow_sub₀ (hne g hg)]
    ring
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    show dR (chi (m - 1)) X (show ℂ from y) = dR (chi m) X (show ℂ from y) - ∑ d, X d 0 • (show ℂ from y)
    generalize (show ℂ from y) = z
    simp [dR_chi]; ring
  · funext a; obtain rfl : a = 0 := Subsingleton.elim _ _; simp [tensOne]
  · show ∑ c : Fin 1, (if ε c then 1 else -1 : ℂ) * ⟪x c, (y : ℂ)⟫_ℂ = (((if ε 0 then 1 else -1 : ℝ)) : ℂ) * ⟪x 0, (y : ℂ)⟫_ℂ
    by_cases h : ε 0 <;> simp [h]
end GlobalTheory.SepReal
