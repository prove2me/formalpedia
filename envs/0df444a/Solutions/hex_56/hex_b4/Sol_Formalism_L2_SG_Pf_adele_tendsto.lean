-- Prove2me | solution 1 for Formalism.L2.SG.Pf.adele_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:30.521704+00:00
-- url     : https://prove2.me/submissions/b1df463c-afb0-4696-a084-757ebdeb4bc6

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_97.hex_cc.Thm_Formalism_L2_SG_Pf_inf_tendsto
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (μf : Measure I.Gf) [SigmaFinite μf] {A : Set I.GA} (hA : MeasurableSet A)
    (hfin : I.muA μf A ≠ ∞) :
    Tendsto (fun g : I.Ginf => I.muA μf (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A)) (𝓝 1) (𝓝 0) := by
  have hslice : ∀ (g : I.Ginf) (y : I.Gf),
      (fun x : I.Ginf => (x, y)) ⁻¹' (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A)
        = (fun x : I.Ginf => (x, y)) ⁻¹' A \ (fun x => x * g) ⁻¹' ((fun x : I.Ginf => (x, y)) ⁻¹' A) := by
    intro g y
    ext x
    simp [Set.mem_diff]
  have hmA : ∀ y : I.Gf, MeasurableSet ((fun x : I.Ginf => (x, y)) ⁻¹' A) := fun y => by
    first
    | exact hA.preimage measurable_prod_mk_right
    | exact hA.preimage measurable_prodMk_right
    | exact hA.preimage (measurable_id.prodMk measurable_const)
    | exact hA.preimage (measurable_id.prod_mk measurable_const)
  have hB : ∀ g : I.Ginf, MeasurableSet (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A) := fun g =>
    hA.diff (hA.preimage (measurable_mul_const _))
  have hF : ∀ g : I.Ginf, I.muA μf (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A)
      = ∫⁻ y, ProjRows.muInf I ((fun x : I.Ginf => (x, y)) ⁻¹' (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A)) ∂μf := by
    intro g
    unfold AutInst.muA
    exact Measure.prod_apply_symm (hB g)
  have hAint : ∫⁻ y, ProjRows.muInf I ((fun x : I.Ginf => (x, y)) ⁻¹' A) ∂μf ≠ ∞ := by
    have e : I.muA μf A = ∫⁻ y, ProjRows.muInf I ((fun x : I.Ginf => (x, y)) ⁻¹' A) ∂μf := by
      unfold AutInst.muA
      exact Measure.prod_apply_symm hA
    rw [← e]
    exact hfin
  have hmeasA : Measurable fun y : I.Gf => ProjRows.muInf I ((fun x : I.Ginf => (x, y)) ⁻¹' A) := by
    first
    | exact measurable_measure_prod_mk_right hA
    | exact measurable_measure_prodMk_right hA
  simp_rw [hF]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ : I.Gf, (0 : ℝ≥0∞) ∂μf by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun y => ProjRows.muInf I ((fun x : I.Ginf => (x, y)) ⁻¹' A)) ?_ ?_ hAint ?_
  · filter_upwards with g
    first
    | exact measurable_measure_prod_mk_right (hB g)
    | exact measurable_measure_prodMk_right (hB g)
  · filter_upwards with g
    filter_upwards with y
    exact measure_mono (fun x hx => hx.1)
  · filter_upwards [ae_lt_top hmeasA hAint] with y hy
    have e : (fun g : I.Ginf => ProjRows.muInf I
        ((fun x : I.Ginf => (x, y)) ⁻¹' (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A)))
        = fun g : I.Ginf => ProjRows.muInf I ((fun x : I.Ginf => (x, y)) ⁻¹' A \
            (fun x => x * g) ⁻¹' ((fun x : I.Ginf => (x, y)) ⁻¹' A)) :=
      funext fun g => by rw [hslice g y]
    rw [e]
    exact inf_tendsto I (hmA y) hy.ne
end Formalism.L2.SG.Pf
