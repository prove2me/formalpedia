-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_Fmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:25:41.877962+00:00
-- url     : https://prove2.me/submissions/6935bdf5-e8b5-42d2-b9f4-9ed698235fe3

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
import Theorems.hex_81.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_ppc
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
theorem _root_.solution (ε : Fin n → Bool) : MeasurePreserving (Fmap ε) volume volume := by
  haveI s1 : SigmaFinite (Measure.pi fun _ : KPair ε => (volume : Measure ℂ)) :=
    Measure.pi.sigmaFinite _
  haveI s2 : SigmaFinite (Measure.pi fun _ : PCoord ε => (volume : Measure ℂ)) :=
    Measure.pi.sigmaFinite _
  haveI s3 : SigmaFinite (volume : Measure (KPair ε → ℂ)) := s1
  haveI s4 : SigmaFinite (volume : Measure (PCoord ε → ℂ)) := s2
  haveI s5 : SigmaFinite (Measure.pi fun _ : KPair ε => (Measure.pi fun _ : Fin 2 => (volume : Measure ℂ))) :=
    Measure.pi.sigmaFinite _
  haveI s6 : SigmaFinite (Measure.pi fun _ : PCoord ε => (Measure.pi fun _ : Fin 2 => (volume : Measure ℂ))) :=
    Measure.pi.sigmaFinite _
  have U1 := mp_ppc (volume : Measure (KCo ε)) (volume : Measure (PCoord ε → ℂ))
    (volume : Measure (KCo ε)) (volume : Measure (PCoord ε → ℂ))
  have U2 := (mp_ppc (volume : Measure (Fin n → ℝ)) (volume : Measure (KPair ε → ℂ))
    (volume : Measure (Fin n → ℝ)) (volume : Measure (KPair ε → ℂ))).prod
    (MeasurePreserving.id ((volume : Measure (PCoord ε → ℂ)).prod (volume : Measure (PCoord ε → ℂ))))
  have hC := MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod
  have hR := (measurePreserving_pi (fun _ : Fin n => (volume : Measure ℝ).prod (volume : Measure ℝ))
    (fun _ => (volume : Measure ℂ)) (fun _ => hC)).comp
    (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => (volume : Measure ℝ))
        (fun _ => (volume : Measure ℝ))))
  have hF2 := MeasurePreserving.symm (MeasurableEquiv.piFinTwo (fun _ => ℂ))
    (measurePreserving_piFinTwo (fun _ => (volume : Measure ℂ)))
  have hK := (measurePreserving_pi (fun _ : KPair ε => (volume : Measure ℂ).prod (volume : Measure ℂ))
    (fun _ => Measure.pi fun _ : Fin 2 => (volume : Measure ℂ)) (fun _ => hF2)).comp
    (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (KPair ε))
      (measurePreserving_arrowProdEquivProdArrow ℂ ℂ (KPair ε) (fun _ => (volume : Measure ℂ))
        (fun _ => (volume : Measure ℂ))))
  have hPp := (measurePreserving_pi (fun _ : PCoord ε => (volume : Measure ℂ).prod (volume : Measure ℂ))
    (fun _ => Measure.pi fun _ : Fin 2 => (volume : Measure ℂ)) (fun _ => hF2)).comp
    (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (PCoord ε))
      (measurePreserving_arrowProdEquivProdArrow ℂ ℂ (PCoord ε) (fun _ => (volume : Measure ℂ))
        (fun _ => (volume : Measure ℂ))))
  have hQ := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Qp ε => Measure.pi fun _ : Fin 2 => (volume : Measure ℂ))).comp (hK.prod hPp)
  have U3 := measurePreserving_prodAssoc
    ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin n → ℝ)))
    ((volume : Measure (KPair ε → ℂ)).prod (volume : Measure (KPair ε → ℂ)))
    ((volume : Measure (PCoord ε → ℂ)).prod (volume : Measure (PCoord ε → ℂ)))
  have h := (hR.prod hQ).comp (U3.comp (U2.comp U1))
  convert h using 1
  all_goals try (with_reducible rfl)
  all_goals try rfl
  funext st
  refine Prod.ext ?_ ?_
  · funext a
    clear U1 U2 U3 hC hR hF2 hK hPp hQ h s1 s2 s3 s4 s5 s6
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd, Complex.equivRealProd, Fmap] <;> rfl
  · funext q
    rcases q with k | p <;> funext i <;> fin_cases i <;> rfl
end ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
