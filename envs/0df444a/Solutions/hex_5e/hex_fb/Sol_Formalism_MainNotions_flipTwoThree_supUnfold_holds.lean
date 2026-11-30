-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.supUnfold_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:00:55.775147+00:00
-- url     : https://prove2.me/submissions/bd75e756-bd95-42bb-a7d0-3a8c56f602c3

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_be.hex_bb.Thm_Formalism_MainNotions_flipTwoThree_b_card_Gx
import Theorems.hex_2d.hex_d0.Thm_Formalism_MainNotions_flipTwoThree_dens_trans
import Theorems.hex_e0.hex_a9.Thm_Formalism_MainNotions_flipTwoThree_Hq_cont
import Theorems.hex_1c.hex_be.Thm_Formalism_MainNotions_flipTwoThree_dens_cont
import Theorems.hex_56.hex_4f.Thm_Formalism_MainNotions_flipTwoThree_dens_nonneg
import Theorems.hex_c4.hex_7d.Thm_Formalism_MainNotions_flipTwoThree_unfold_le
import Theorems.hex_c1.hex_54.Thm_Formalism_MainNotions_flipTwoThree_gauss_mv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) : SupUnfold D := by
  intro i s T Th hA B hB z
  have hB0 : 0 ≤ B := le_trans (tsum_nonneg fun _ => (Real.exp_pos _).le) (hB 0).2
  have hl0 : 0 ≤ T.l2Sq Th := by
    unfold Torus.l2Sq
    exact integral_nonneg fun x => dens_nonneg D i s Th x
  have hFd : Differentiable ℂ (trans D i s (-z) Th) := by
    unfold trans Hherm
    have h1 : Differentiable ℂ fun w : Gx D i → ℂ => Th (w - -z) := hA.1.comp (by fun_prop)
    refine h1.mul (Differentiable.cexp ?_)
    fun_prop
  have h1 := gauss_mv D i s _ hFd
  have e0 : ‖trans D i s (-z) Th 0‖ ^ 2 = dens D i s Th z := by
    have h := dens_trans D i s (-z) Th 0
    unfold dens at h ⊢
    have hH0 : Hq D i s 0 = 0 := by unfold Hq; simp
    rw [hH0, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at h
    exact h
  have e1 : ∀ w, ENNReal.ofReal (‖trans D i s (-z) Th w‖ ^ 2) * ENNReal.ofReal (rho D i s w) =
      ENNReal.ofReal (2 ^ gDim D i) *
        ENNReal.ofReal (dens D i s Th (z + w) * Real.exp (-Real.pi * Hq D i s w)) := by
    intro w
    have h := dens_trans D i s (-z) Th w
    rw [sub_neg_eq_add, add_comm w z] at h
    rw [← h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold dens rho
    rw [b_card_Gx, show -(2 * Real.pi) * Hq D i s w = -Real.pi * Hq D i s w + -Real.pi * Hq D i s w by ring,
      Real.exp_add]
    ring
  simp only [e0, e1] at h1
  rw [lintegral_const_mul _ (by
    have := dens_cont D i s Th hA.1.continuous
    have := Hq_cont D i s
    exact (Continuous.measurable (by fun_prop)).ennreal_ofReal)] at h1
  have h2 := le_trans h1 (mul_le_mul_right (unfold_le D i s T Th hA B hB z) _)
  rw [← ENNReal.ofReal_mul (by positivity)] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  linarith [h3]
end Formalism.MainNotions.flipTwoThree
