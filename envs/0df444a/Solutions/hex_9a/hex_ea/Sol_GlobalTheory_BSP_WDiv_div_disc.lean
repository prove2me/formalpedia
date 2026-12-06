-- Prove2me | solution 1 for GlobalTheory.BSP.WDiv.div_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:37.954231+00:00
-- url     : https://prove2.me/submissions/dde48e2a-ab73-45a7-9b9f-1a435eed82fb

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Theorems.hex_06.hex_0e.Thm_GlobalTheory_BSP_WDiv_div_ball
import Theorems.hex_10.hex_91.Thm_GlobalTheory_BSP_WDiv_isDiscMap_cMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_BSP_denseRange_ofPre
import Theorems.hex_2b.hex_a6.Thm_GlobalTheory_BSP_norm_toDisc_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDiv
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
variable {l ρ E e}
namespace GlobalTheory.BSP.WDiv
theorem _root_.solution [hl : Fact l.Prime] (hρ0 : 0 < ρ)
    (hm : ∀ (b : ℕ) (a : R⟦X⟧), Div l ρ E e ((ρ : ℝ) ^ b / (ρ : ℝ) ^ e) (algebraMap R⟦X⟧ _ (X ^ b * a)))
    (y : Disc l (X : R⟦X⟧) ρ) : ∃ (q : Disc l (X : R⟦X⟧) ρ) (c : Fin e → Disc l (0 : R) 1),
      y = toDisc l X ρ E * q + ∑ i, cMap l R ρ (c i) * toDisc l X ρ (X ^ (i : ℕ)) := by
  have h0 : (0 : ℝ) < ρ := hρ0
  set ι : Disc l (0 : R) 1 →+* Disc l (X : R⟦X⟧) ρ := cMap l R ρ with hι
  have hιm : IsDiscMap C ι := isDiscMap_cMap
  have hιp : ∀ x, ι (ofPre l (0 : R) 1 x) = ofPre l X ρ (preMap l (0 : R) 1 (X : R⟦X⟧) ρ C x) := by
    have e : ι.comp (ofPre l (0 : R) 1) = (ofPre l X ρ).comp (preMap l (0 : R) 1 (X : R⟦X⟧) ρ C) :=
      IsLocalization.ringHom_ext (Submonoid.powers (l : R)) (RingHom.ext fun a =>
        (hιm.ext a).trans (congrArg (ofPre l X ρ) (preMap_alg (l := l) (u := (0 : R)) (ρ := 1) (u' := (X : R⟦X⟧))
          (ρ' := ρ) (C : R →+* R⟦X⟧) a)).symm)
    exact fun x => RingHom.congr_fun e x
  let f0 : (Disc l (X : R⟦X⟧) ρ × (Fin e → Disc l (0 : R) 1)) →+ Disc l (X : R⟦X⟧) ρ :=
    { toFun := fun g => toDisc l X ρ E * g.1 + ∑ i, ι (g.2 i) * toDisc l X ρ (X ^ (i : ℕ))
      map_zero' := by simp
      map_add' := fun g g' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        ring }
  have hb : ∀ g, ‖f0 g‖ ≤ (1 + e) * ‖g‖ := fun g => by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul (norm_toDisc_le _) (norm_fst_le g) (norm_nonneg _) zero_le_one)) ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ ‖g‖ fun i _ => ?_).trans (by simp)
    refine (norm_mul_le _ _).trans ((mul_le_mul ((hιm.norm_le _).trans ((norm_le_pi_norm _ i).trans
      (norm_snd_le g))) (norm_toDisc_le _) (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le)
  let f := f0.mkNormedAddGroupHom _ hb
  have hs : f.SurjectiveOnWith (ofPre l (X : R⟦X⟧) ρ).toAddMonoidHom.range (2 / (ρ : ℝ) ^ e) := by
    rintro _ ⟨x, rfl⟩
    change ∃ g, f0 g = ofPre l X ρ x ∧ ‖g‖ ≤ _ * ‖ofPre l X ρ x‖
    rcases (norm_nonneg (ofPre l X ρ x)).eq_or_lt with h | h
    · exact ⟨0, by rw [map_zero, norm_eq_zero.1 h.symm], by rw [← h]; simp⟩
    · have hx : x ∈ ball l (X : R⟦X⟧) ρ (2 * ‖ofPre l X ρ x‖) :=
        mem_ball_of_gauge_lt _ _ _ (by rw [← norm_ofPre]; linarith)
      obtain ⟨q, hq, c, hc, h2⟩ := div_ball hl.out.pos hρ0 hm hx 1
      rw [one_smul] at h2
      have hp : 0 < 2 * ‖ofPre l X ρ x‖ / (ρ : ℝ) ^ e := by positivity
      refine ⟨(ofPre _ _ _ q, fun i => ofPre _ _ _ (c i)), ?_, ?_⟩
      · conv_rhs => rw [h2]
        simp only [f0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_mul, map_sum, hιp]
        rfl
      · rw [div_mul_eq_mul_div]
        refine max_le ?_ ((pi_norm_le_iff_of_nonneg hp.le).2 fun i => ?_)
        · exact (norm_ofPre _ _ _ _).trans_le (gauge_le _ _ _ hp hq)
        · exact (norm_ofPre _ _ _ _).trans_le (gauge_le _ _ _ hp (hc i))
  obtain ⟨g, hg, -⟩ := controlled_closure_of_complete (by positivity) one_pos hs y (denseRange_ofPre l X ρ y)
  exact ⟨g.1, g.2, hg.symm⟩
end GlobalTheory.BSP.WDiv
