-- Prove2me | solution 1 for GlobalTheory.SmallBallProd.vol_prod_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:38.361512+00:00
-- url     : https://prove2.me/submissions/797e2480-1648-460a-b573-aacca31e1f9d

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_fe.hex_61.Thm_GlobalTheory_SmallBallProd_vol_level
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd
namespace GlobalTheory.SmallBallProd
theorem _root_.solution (d e : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure (EuclideanSpace ℝ (Fin e))))
        {y | Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) ≤ s}
      = ENNReal.ofReal (s ^ (d + e)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + e))) 1) := by

  let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin (d + e)) :=
    fun y => WithLp.toLp 2 (MeasurableEquiv.piCongrLeft (fun _ : Fin (d + e) => ℝ) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => ℝ)).symm
        (WithLp.ofLp y.1, WithLp.ofLp y.2)))
  have hΦ : MeasurePreserving Φ
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure (EuclideanSpace ℝ (Fin e))))
      volume := by
    have h1 := (PiLp.volume_preserving_ofLp (Fin d)).prod (PiLp.volume_preserving_ofLp (Fin e))
    have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin e => ℝ)
    have h3 := volume_measurePreserving_piCongrLeft (fun _ : Fin (d + e) => ℝ) finSumFinEquiv
    have h4 := PiLp.volume_preserving_toLp (Fin (d + e))
    exact h4.comp (h3.comp (h2.comp h1))
  have hnorm : ∀ y, ‖Φ y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 := by
    intro y
    have hL : ∀ i : Fin d, (Φ y).ofLp (finSumFinEquiv (Sum.inl i)) = y.1.ofLp i := fun i => by
      show (Equiv.piCongrLeft (fun _ : Fin (d + e) => ℝ) finSumFinEquiv
          ((Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => ℝ)).symm (y.1.ofLp, y.2.ofLp)))
          (finSumFinEquiv (Sum.inl i)) = y.1.ofLp i
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    have hR : ∀ j : Fin e, (Φ y).ofLp (finSumFinEquiv (Sum.inr j)) = y.2.ofLp j := fun j => by
      show (Equiv.piCongrLeft (fun _ : Fin (d + e) => ℝ) finSumFinEquiv
          ((Equiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => ℝ)).symm (y.1.ofLp, y.2.ofLp)))
          (finSumFinEquiv (Sum.inr j)) = y.2.ofLp j
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [hL, hR]
  have hT : MeasurableSet {z : EuclideanSpace ℝ (Fin (d + e)) | Real.sqrt (‖z‖ ^ 2) ≤ s} :=
    measurableSet_le (Real.continuous_sqrt.measurable.comp (continuous_norm.pow 2).measurable)
      measurable_const
  have hpre : Φ ⁻¹' {z : EuclideanSpace ℝ (Fin (d + e)) | Real.sqrt (‖z‖ ^ 2) ≤ s}
      = {y | Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) ≤ s} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hnorm]
  rw [← hpre, hΦ.measure_preimage hT.nullMeasurableSet, vol_level (d + e) s hs]
end GlobalTheory.SmallBallProd
