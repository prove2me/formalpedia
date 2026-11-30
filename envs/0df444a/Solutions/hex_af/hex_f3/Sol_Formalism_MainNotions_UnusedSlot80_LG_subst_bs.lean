-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.subst_bs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:59.733197+00:00
-- url     : https://prove2.me/submissions/fb746898-cf56-4ddc-b6f2-a9e3f1a85155

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_96.hex_3f.Thm_Formalism_MainNotions_UnusedSlot80_LG_cc_map
import Theorems.hex_5c.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_LG_bs_ode
import Theorems.hex_f0.hex_3c.Thm_Formalism_MainNotions_UnusedSlot80_LG_ode_unique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (l : ℕ) (hl : 1 ≤ l) (r : R) :
    subst ((1 + X) ^ l - 1 : PowerSeries O) (binomialSeries O r) = binomialSeries O ((l : R) * r) := by
  have hW0 : constantCoeff ((1 + X) ^ l - 1 : PowerSeries O) = 0 := by simp
  have hs : HasSubst ((1 + X) ^ l - 1 : PowerSeries O) := HasSubst.of_constantCoeff_zero' hW0
  let σ : PowerSeries O →ₐ[O] PowerSeries O := substAlgHom hs
  have hσ : ∀ f, σ f = subst ((1 + X) ^ l - 1 : PowerSeries O) f := fun f =>
    congrFun (coe_substAlgHom hs) f
  have hσX : σ X = (1 + X) ^ l - 1 := substAlgHom_X hs
  have hσ0 : constantCoeff (σ X) = 0 := by rw [hσX]; exact hW0
  rw [← hσ]
  apply ode_unique (algebraMap R O ((l : R) * r))
  · rw [cc_map σ hσ0, binomialSeries_constantCoeff, binomialSeries_constantCoeff]
  · have hd : derivative O ((1 + X) ^ l - 1 : PowerSeries O) = (l : PowerSeries O) * (1 + X) ^ (l - 1) := by
      simp only [map_sub, derivative_pow, map_add, derivative_X, derivative_one, zero_add, mul_one,
        sub_zero]
    have h1 : (1 + X : PowerSeries O) * (1 + X) ^ (l - 1) = (1 + X) ^ l := by
      rw [← pow_succ']; congr 1; omega
    have h2 : σ (1 + X) = (1 + X) ^ l := by rw [map_add, map_one, hσX]; ring
    have h3 : (1 + X) ^ l * σ (derivative O (binomialSeries O r)) =
        algebraMap O (PowerSeries O) (algebraMap R O r) * σ (binomialSeries O r) := by
      have := congrArg σ (bs_ode (O := O) r)
      rw [map_mul, map_mul, h2, AlgHom.commutes] at this
      exact this
    have hdG : derivative O (σ (binomialSeries O r)) =
        σ (derivative O (binomialSeries O r)) * ((l : PowerSeries O) * (1 + X) ^ (l - 1)) := by
      rw [hσ, hσ, derivative_subst hs, hd]
    rw [hdG, map_mul, map_natCast, map_mul, map_natCast]
    calc (1 + X) * (σ (derivative O (binomialSeries O r)) * ((l : PowerSeries O) * (1 + X) ^ (l - 1)))
        = (l : PowerSeries O) * ((1 + X) ^ l * σ (derivative O (binomialSeries O r))) := by
          rw [← h1]; ring
      _ = _ := by rw [h3]; ring
  · exact bs_ode _
end Formalism.MainNotions.UnusedSlot80.LG
