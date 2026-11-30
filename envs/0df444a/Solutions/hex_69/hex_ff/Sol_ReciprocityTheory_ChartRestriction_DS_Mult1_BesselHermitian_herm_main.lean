-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian.herm_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:13:29.564246+00:00
-- url     : https://prove2.me/submissions/d3e4b00f-dc3c-4614-bc37-b33ac073b608

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ab.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeHerm
import Theorems.hex_b6.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_ae_SSh
import Theorems.hex_fc.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_mp_Ivh
import Theorems.hex_dd.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_key
import Theorems.hex_0b.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_inner_int
import Theorems.hex_d5.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_int_adj
import Theorems.hex_ad.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_int_swap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
  (D : RealPlaceData k r Wp Wp) (X : SigData k r)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
theorem _root_.solution (hCI : ConjInv D) (hInv : HaarInv) (hCG : ClosedG) (hCW : ClosedW) (hCN : ClosedN)
    (hUN : UWNormal) (hEA : EllAdd) (u u' : X.Hs) (η ξ : Wp) :
    ⟪ξ, beOp D X u u' η⟫_ℂ = ⟪beOp D X u' u ξ, η⟫_ℂ := by
  unfold beOp
  by_cases hI : Integrable (beInt D X u u') (D.μW.prod D.μN)
  · have hJ := int_swap D X hCI hInv hCG hCW hCN hUN hEA u u' hI
    have hmp := mp_Ivh D hCI hInv hCW hCN
    have hA := int_adj hI
    have e1 : ∫ p, beInt D X u' u p ∂(D.μW.prod D.μN) =
        ∫ p, ContinuousLinearMap.adjoint (beInt D X u u' p) ∂(D.μW.prod D.μN) := by
      have e2 : ∫ p, beInt D X u' u p ∂(D.μW.prod D.μN) = ∫ p, beInt D X u' u (Ivh p) ∂(D.μW.prod D.μN) := by
        conv_lhs => rw [← hmp.map_eq]
        exact integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hJ.aestronglyMeasurable)
      rw [e2]
      refine integral_congr_ae ?_
      filter_upwards [ae_SSh D] with p hp
      exact key D X hCG hCW hCN hUN hEA u u' hp
    rw [e1]
    calc ⟪ξ, (∫ p, beInt D X u u' p ∂(D.μW.prod D.μN)) η⟫_ℂ
        = ∫ p, ⟪ξ, beInt D X u u' p η⟫_ℂ ∂(D.μW.prod D.μN) := inner_int hI ξ η
      _ = starRingEnd ℂ (starRingEnd ℂ (∫ p, ⟪ξ, beInt D X u u' p η⟫_ℂ ∂(D.μW.prod D.μN))) :=
          (Complex.conj_conj _).symm
      _ = starRingEnd ℂ (∫ p, starRingEnd ℂ ⟪ξ, beInt D X u u' p η⟫_ℂ ∂(D.μW.prod D.μN)) := by
          rw [integral_conj]
      _ = starRingEnd ℂ (∫ p, ⟪η, ContinuousLinearMap.adjoint (beInt D X u u' p) ξ⟫_ℂ ∂(D.μW.prod D.μN)) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          show starRingEnd ℂ ⟪ξ, beInt D X u u' p η⟫_ℂ = ⟪η, ContinuousLinearMap.adjoint (beInt D X u u' p) ξ⟫_ℂ
          rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
      _ = starRingEnd ℂ ⟪η, (∫ p, ContinuousLinearMap.adjoint (beInt D X u u' p) ∂(D.μW.prod D.μN)) ξ⟫_ℂ := by
          rw [inner_int hA η ξ]
      _ = _ := inner_conj_symm _ _
  · have hJ : ¬ Integrable (beInt D X u' u) (D.μW.prod D.μN) := fun h =>
      hI (int_swap D X hCI hInv hCG hCW hCN hUN hEA u' u h)
    rw [integral_undef hI, integral_undef hJ]
    simp
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
