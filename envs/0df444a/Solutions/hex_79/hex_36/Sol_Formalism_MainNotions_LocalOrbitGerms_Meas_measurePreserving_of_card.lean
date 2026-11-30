-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Meas.measurePreserving_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:56.825517+00:00
-- url     : https://prove2.me/submissions/e17557e3-cf1b-4445-936b-eb501f64d12c

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_3f.hex_db.Thm_Formalism_MainNotions_LocalOrbitGerms_Meas_skew
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Meas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
namespace Formalism.MainNotions.LocalOrbitGerms.Meas
theorem _root_.solution (ρ : ι → ℕ) (N : ℕ) : ∀ (g : (ι → E) → ι → E), Measurable g →
    (∀ i x x', (∀ j, ρ j < ρ i → x j = x' j) → g x i = g x' i) →
    (∀ x i, N ≤ ρ i → g x i = 0) →
    ∃ e : (ι → E) ≃ᵐ (ι → E), (∀ x, e x = x + g x) ∧
      MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  induction N with
  | zero =>
    intro g _ _ hsupp
    refine ⟨MeasurableEquiv.refl _, fun x => ?_, MeasurePreserving.id _⟩
    funext i
    simp [hsupp x i (Nat.zero_le _)]
  | succ N ih =>
    intro g hg hdep hsupp
    let S : ι → Prop := fun i => ρ i = N
    let g1 : (ι → E) → ι → E := fun x i => if ρ i = N then g x i else 0
    let g0 : (ι → E) → ι → E := fun x i => if ρ i < N then g x i else 0
    have hg1 : Measurable g1 := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : ρ i = N
      · simp only [g1, h, if_true]
        exact (measurable_pi_apply i).comp hg
      · simp only [g1, h, if_false]
        exact measurable_const
    have hg0 : Measurable g0 := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : ρ i < N
      · simp only [g0, h, if_true]
        exact (measurable_pi_apply i).comp hg
      · simp only [g0, h, if_false]
        exact measurable_const
    have hdep1 : ∀ x x', (∀ j, ¬ S j → x j = x' j) → g1 x = g1 x' := by
      intro x x' h
      funext i
      simp only [g1]
      split_ifs with hi
      · exact hdep i x x' fun j hj => h j (by simp only [S]; omega)
      · rfl
    have hsupp1 : ∀ x i, ¬ S i → g1 x i = 0 := by
      intro x i hi
      simp only [g1]
      rw [if_neg hi]
    obtain ⟨e0, he0, hm0⟩ := ih g0 hg0
      (by
        intro i x x' h
        simp only [g0]
        split_ifs with hi
        · exact hdep i x x' h
        · rfl)
      (by
        intro x i hi
        simp only [g0]
        rw [if_neg (not_lt.2 hi)])
    refine ⟨(skewEquiv S g1 hg1 hdep1 hsupp1).trans e0, fun x => ?_,
      (skew μ S g1 hg1 hdep1 hsupp1).trans hm0⟩
    rw [MeasurableEquiv.trans_apply, he0]
    have hskew : skewEquiv S g1 hg1 hdep1 hsupp1 x = x + g1 x := rfl
    rw [hskew]
    have h0 : g0 (x + g1 x) = g0 x := by
      funext i
      simp only [g0]
      split_ifs with hi
      · apply hdep i
        intro j hj
        simp only [Pi.add_apply, g1]
        rw [if_neg (by omega)]
        simp
      · rfl
    rw [h0]
    funext i
    simp only [Pi.add_apply, g0, g1]
    by_cases h1 : ρ i < N
    · rw [if_neg (by omega), if_pos h1]
      simp
    · by_cases h2 : ρ i = N
      · rw [if_pos h2, if_neg h1]
        simp
      · rw [if_neg h2, if_neg h1, hsupp x i (by omega)]
        simp
end Formalism.MainNotions.LocalOrbitGerms.Meas
