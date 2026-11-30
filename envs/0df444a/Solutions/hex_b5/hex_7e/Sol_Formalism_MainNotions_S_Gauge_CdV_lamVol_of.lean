-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.CdV.lamVol_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:57:23.210131+00:00
-- url     : https://prove2.me/submissions/9e285f21-c7e1-4296-ad1e-117b6e4908f5

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_9c.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TraceMulConjTransposeReal
import Definitions.hex_9f.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfV
import Theorems.hex_f6.hex_14.Thm_Formalism_MainNotions_S_Gauge_CdV_preimage_ballU
import Theorems.hex_d3.hex_e7.Thm_Formalism_MainNotions_S_Gauge_CdV_mp_aF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge Formalism.MainNotions.S.Gauge.CdV
variable {n P Q : ℕ}
local notation "ι" => Fin P ⊕ Fin Q
variable (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n)
  (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
namespace Formalism.MainNotions.S.Gauge.CdV
theorem _root_.solution (hC : MpCF (ι × ι)) : LamVol ε e := by
  intro h1 h2 lam hlam r
  have hcl : IsClosed ((Formalism.BasicNotions.lieU P Q : Submodule ℝ (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ)) := by
    have : ((Formalism.BasicNotions.lieU P Q : Submodule ℝ (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ)) =
        {X | Xᴴ * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * X = 0} := rfl
    rw [this]
    exact isClosed_eq ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).add
      (continuous_const.matrix_mul continuous_id)) continuous_const
  haveI : LocallyCompactSpace (Matrix ι ι ℂ) := inferInstanceAs (LocallyCompactSpace (ι → ι → ℂ))
  haveI : SecondCountableTopology (Matrix ι ι ℂ) := inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  haveI : SecondCountableTopology (Formalism.BasicNotions.lieU P Q) :=
    TopologicalSpace.Subtype.secondCountableTopology ((Formalism.BasicNotions.lieU P Q : Submodule ℝ (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ))
  haveI : LocallyCompactSpace (Formalism.BasicNotions.lieU P Q) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI := hlam.1
  have hφm : Measurable (phiC ε e h1 h2) := (phiC ε e h1 h2).continuous.measurable
  haveI hH : ((volume : Measure (EL ε)).map (phiC ε e h1 h2)).IsAddHaarMeasure := by
    first
    | infer_instance
    | exact (phiC ε e h1 h2).isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, lam = c • (volume : Measure (EL ε)).map (phiC ε e h1 h2) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul lam _⟩
  have hνν : ((volume : Measure (EL ε)).map (phiC ε e h1 h2)).prod ((volume : Measure (EL ε)).map (phiC ε e h1 h2)) =
      ((volume : Measure (EL ε)).prod volume).map (Prod.map (phiC ε e h1 h2) (phiC ε e h1 h2)) :=
    Measure.map_prod_map _ _ hφm hφm
  have hA : Continuous fun ab : Formalism.BasicNotions.lieU P Q × Formalism.BasicNotions.lieU P Q => (ab.1 : Matrix ι ι ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hB : Continuous fun ab : Formalism.BasicNotions.lieU P Q × Formalism.BasicNotions.lieU P Q => (ab.2 : Matrix ι ι ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hF' : Continuous (fun ab : Formalism.BasicNotions.lieU P Q × Formalism.BasicNotions.lieU P Q =>
      (ab.1 : Matrix ι ι ℂ) + Complex.I • (ab.2 : Matrix ι ι ℂ)) := hA.add (hB.const_smul Complex.I)
  have hF : Measurable (fun ab : Formalism.BasicNotions.lieU P Q × Formalism.BasicNotions.lieU P Q =>
      Formalism.BasicNotions.entries ((ab.1 : Matrix ι ι ℂ) + Complex.I • (ab.2 : Matrix ι ι ℂ))) :=
    (continuous_pi fun k : ι × ι => hF'.matrix_elem k.1 k.2).measurable
  have h := hlam.2
  rw [hc, Measure.prod_smul_left, Measure.prod_smul_right, hνν, Measure.map_smul, Measure.map_smul,
    Measure.map_map hF (hφm.prodMap hφm)] at h
  change c • c • Measure.map (aF ε e h1 h2) ((volume : Measure (EL ε)).prod volume) = volume at h
  rw [(mp_aF ε e h1 h2 hC).map_eq] at h
  have hK : 0 < volume (Metric.closedBall (0 : (ι × ι) → ℂ) 1) := Metric.measure_closedBall_pos _ _ one_pos
  have hK' : volume (Metric.closedBall (0 : (ι × ι) → ℂ) 1) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hx : 0 < (volume (Metric.closedBall (0 : (ι × ι) → ℂ) 1)).toReal := ENNReal.toReal_pos hK.ne' hK'
  have hv := congrArg (fun μ : Measure ((ι × ι) → ℂ) => (μ (Metric.closedBall 0 1)).toReal) h
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at hv
  have hcc : ((c : ℝ) * c) = 1 := by
    have h3 : ((c : ℝ) * c) * (volume (Metric.closedBall (0 : (ι × ι) → ℂ) 1)).toReal =
        1 * (volume (Metric.closedBall (0 : (ι × ι) → ℂ) 1)).toReal := by
      rw [one_mul]
      linear_combination hv
    exact mul_right_cancel₀ hx.ne' h3
  have hc1 : c = 1 := by
    have h0 : (0 : ℝ) ≤ c := c.2
    have : (c : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  have hballm : MeasurableSet (Formalism.BasicNotions.ballU P Q r) := by
    apply IsOpen.measurableSet
    apply isOpen_lt _ continuous_const
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_subtype_val.matrix_elem i j).norm
  rw [hc, hc1, one_smul, Measure.map_apply hφm hballm, preimage_ballU]
end Formalism.MainNotions.S.Gauge.CdV
