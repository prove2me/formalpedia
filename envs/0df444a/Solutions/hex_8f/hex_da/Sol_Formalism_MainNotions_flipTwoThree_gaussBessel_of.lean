-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.gaussBessel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:21:36.431368+00:00
-- url     : https://prove2.me/submissions/59a49096-295c-49d6-83d7-d075258b0f97

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_4a.hex_e3.Thm_Formalism_MainNotions_flipTwoThree_gauss1
import Theorems.hex_89.hex_b7.Thm_Formalism_MainNotions_flipTwoThree_gauss0
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MeasureTheory
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (h : PolyBessel) : GaussBessel := by
  intro ι _ ε F c S2 hε hF hb E
  have hε1 : ∀ g, 0 < 1 + ε g := fun g => by have := hε g; linarith
  have hpt : ∀ z : ι → ℂ,
      ∑ e ∈ E, ‖c e‖ ^ 2 * ∏ g, (‖z g‖ ^ (2 * e g) * Real.exp (-((1 + ε g) * ‖z g‖ ^ 2))) ≤
        S2 * ∏ g, Real.exp (-(ε g * ‖z g‖ ^ 2)) := by
    intro z
    have h1 := h ι F c (S2 * Real.exp (∑ g, ‖z g‖ ^ 2)) z hF (fun w hw => by
      have h0 := hb w
      have e : ∑ g, ‖w g‖ ^ 2 = ∑ g, ‖z g‖ ^ 2 := Finset.sum_congr rfl fun g _ => by rw [hw g]
      rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h0
      exact h0) E
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-∑ g, (1 + ε g) * ‖z g‖ ^ 2)).le
    refine le_trans (le_of_eq ?_) (le_trans h2 (le_of_eq ?_))
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
      ring
    · rw [← Real.exp_sum, mul_assoc, ← Real.exp_add]
      congr 2
      rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
  have hLi : ∀ e ∈ E, Integrable (fun z : ι → ℂ =>
      ‖c e‖ ^ 2 * ∏ g, (‖z g‖ ^ (2 * e g) * Real.exp (-((1 + ε g) * ‖z g‖ ^ 2)))) := fun e _ =>
    (Integrable.fintype_prod (f := fun g (x : ℂ) => ‖x‖ ^ (2 * e g) * Real.exp (-((1 + ε g) * ‖x‖ ^ 2)))
      fun g => (gauss1 (1 + ε g) (hε1 g) (e g)).1).const_mul _
  have hRi : Integrable (fun z : ι → ℂ => S2 * ∏ g, Real.exp (-(ε g * ‖z g‖ ^ 2))) :=
    (Integrable.fintype_prod (f := fun g (x : ℂ) => Real.exp (-(ε g * ‖x‖ ^ 2)))
      fun g => (gauss0 (ε g) (hε g)).1).const_mul _
  have hmono := integral_mono (integrable_finsetSum E hLi) hRi hpt
  rw [integral_finsetSum E hLi, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun g (x : ℂ) => Real.exp (-(ε g * ‖x‖ ^ 2)))] at hmono
  have eL : ∀ e, ∫ z : ι → ℂ, ‖c e‖ ^ 2 * ∏ g, (‖z g‖ ^ (2 * e g) * Real.exp (-((1 + ε g) * ‖z g‖ ^ 2))) =
      (‖c e‖ ^ 2 * ∏ g, (((e g).factorial : ℝ) * ((1 + ε g) ^ (e g + 1))⁻¹)) * Real.pi ^ Fintype.card ι := by
    intro e
    rw [integral_const_mul,
      integral_fintype_prod_volume_eq_prod (fun g (x : ℂ) => ‖x‖ ^ (2 * e g) * Real.exp (-((1 + ε g) * ‖x‖ ^ 2)))]
    simp only [(gauss1 _ (hε1 _) _).2]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  simp only [eL, (gauss0 _ (hε _)).2] at hmono
  rw [← Finset.sum_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc] at hmono
  exact le_of_mul_le_mul_right hmono (by positivity)
end Formalism.MainNotions.flipTwoThree
