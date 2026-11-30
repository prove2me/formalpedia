-- Prove2me | solution 1 for GlobalTheory.LinRed.Model.isLinRed_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:40.678172+00:00
-- url     : https://prove2.me/submissions/c37eb167-cdb5-46df-85f3-c58fb6644106

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open Matrix
open GlobalTheory GlobalTheory.LinRed GlobalTheory.LinRed.Model
variable {n : ℕ}
namespace GlobalTheory.LinRed.Model
theorem _root_.solution (n : ℕ) : IsLinRed {g : Matrix (Fin n) (Fin n) ℂ | IsUnit g} := by
  refine ⟨isUnit_one, fun g hg h hh => IsUnit.mul hg hh, fun g hg => hg, fun g hg => ?_, fun g hg _ => hg, ?_,
    fun g hg => ?_⟩
  · exact Matrix.isUnit_nonsing_inv_iff.2 hg
  · refine isPreconnected_of_forall (1 : Matrix (Fin n) (Fin n) ℂ) fun g hg => ?_
    let p : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • (g - 1).map Polynomial.C).det
    have hp : ∀ t : ℂ, p.eval t = (1 + t • (g - 1)).det := fun t => by
      have := (Polynomial.evalRingHom t).map_det (1 + (Polynomial.X : Polynomial ℂ) • (g - 1).map Polynomial.C)
      simp only [Polynomial.coe_evalRingHom] at this
      rw [this]
      congr 1
      ext i j
      by_cases h : i = j
      · simp [h, Matrix.one_apply]
        try ring
      · simp [h, Matrix.one_apply]
        try ring
    have hp0 : p ≠ 0 := fun h => by simpa [h] using hp 0
    have hfin : {t : ℂ | p.IsRoot t}.Finite := Polynomial.finite_setOf_isRoot hp0
    have hc : IsPathConnected {t : ℂ | p.IsRoot t}ᶜ :=
      hfin.countable.isPathConnected_compl_of_one_lt_rank (by simp)
    have hcont : Continuous fun t : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) + t • (g - 1) := by fun_prop
    refine ⟨(fun t : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) + t • (g - 1)) '' {t : ℂ | p.IsRoot t}ᶜ, ?_, ?_, ?_,
      hc.isConnected.isPreconnected.image _ hcont.continuousOn⟩
    · rintro _ ⟨t, ht, rfl⟩
      have : p.eval t ≠ 0 := ht
      rw [hp] at this
      exact (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit this)
    · refine ⟨0, ?_, by simp⟩
      show ¬ p.eval 0 = 0
      simp [hp]
    · refine ⟨1, ?_, by simp⟩
      show ¬ p.eval 1 = 0
      simpa [hp] using ((Matrix.isUnit_iff_isUnit_det _).1 hg).ne_zero
  · exact IsUnit.star hg
end GlobalTheory.LinRed.Model
