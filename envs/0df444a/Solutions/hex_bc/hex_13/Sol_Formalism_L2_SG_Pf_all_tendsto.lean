-- Prove2me | solution 1 for Formalism.L2.SG.Pf.all_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:04:46.66288+00:00
-- url     : https://prove2.me/submissions/50bedb38-5cc8-43bc-b5a8-80412b14e5e2

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_cc.hex_8a.Thm_Formalism_L2_SG_Pf_reg_norm
import Theorems.hex_2a.hex_85.Thm_Formalism_L2_SG_Pf_ind_tendsto
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
variable (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA)
  (hfd : I.IsFundDom (I.muA μf) fund) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
  (hR : I.IsRightReg μf fund R)
include hfd hR
namespace Formalism.L2.SG.Pf
theorem _root_.solution (F : I.L2 μf fund) : Tendsto (fun g : I.Ginf => R (g, 1) F) (𝓝 1) (𝓝 F) := by
  have hiso : ∀ (g : I.Ginf) (H : I.L2 μf fund), ‖R (g, 1) H‖ = ‖H‖ :=
    fun g H => reg_norm I μf fund hfd R hR g H
  have hsm : ∀ (c : ℂ) (H : I.L2 μf fund), Tendsto (fun g : I.Ginf => R (g, 1) H) (𝓝 1) (𝓝 H) →
      Tendsto (fun g : I.Ginf => R (g, 1) (c • H)) (𝓝 1) (𝓝 (c • H)) := by
    intro c H hH
    simp only [map_smul]
    exact hH.const_smul c
  refine Lp.induction (p := 2) (by simp)
    (fun H => Tendsto (fun g : I.Ginf => R (g, 1) H) (𝓝 1) (𝓝 H)) ?_ ?_ ?_ F
  · intro c s hs hμs
    have hμs' : (I.muA μf).restrict fund s ≠ ∞ := hμs.ne
    have hX : indicatorConstLp 2 hs hμs' c = c • indicatorConstLp 2 hs hμs' (1 : ℂ) := by
      apply Lp.ext
      have h1 : ⇑(indicatorConstLp 2 hs hμs' c) =ᵐ[(I.muA μf).restrict fund] s.indicator fun _ => c :=
        indicatorConstLp_coeFn
      have h2 := Lp.coeFn_smul c (indicatorConstLp 2 hs hμs' (1 : ℂ))
      have h3 : ⇑(indicatorConstLp 2 hs hμs' (1 : ℂ)) =ᵐ[(I.muA μf).restrict fund]
          s.indicator fun _ => (1 : ℂ) :=
        indicatorConstLp_coeFn
      filter_upwards [h1, h2, h3] with x e1 e2 e3
      rw [e1, e2]
      by_cases hx : x ∈ s <;> simp [hx, e3]
    have key := hsm c _ (ind_tendsto I μf fund hfd R hR hs hμs')
    rw [← hX] at key
    exact key
  · intro f₁ f₂ hf₁ hf₂ _ hP₁ hP₂
    have t₁ : Tendsto (fun g : I.Ginf => R (g, 1) (hf₁.toLp f₁)) (𝓝 1) (𝓝 (hf₁.toLp f₁)) := hP₁
    have t₂ : Tendsto (fun g : I.Ginf => R (g, 1) (hf₂.toLp f₂)) (𝓝 1) (𝓝 (hf₂.toLp f₂)) := hP₂
    show Tendsto (fun g : I.Ginf => R (g, 1) (hf₁.toLp f₁ + hf₂.toLp f₂)) (𝓝 1)
      (𝓝 (hf₁.toLp f₁ + hf₂.toLp f₂))
    simp only [map_add]
    exact t₁.add t₂
  · apply isClosed_of_closure_subset
    intro H hH
    rw [Metric.mem_closure_iff] at hH
    show Tendsto (fun g : I.Ginf => R (g, 1) H) (𝓝 1) (𝓝 H)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨H', hH', hd⟩ := hH (ε / 3) (by positivity)
    have t : Tendsto (fun g : I.Ginf => R (g, 1) H') (𝓝 1) (𝓝 H') := hH'
    filter_upwards [Metric.tendsto_nhds.mp t (ε / 3) (by positivity)] with g hg
    have hR' : dist (R (g, 1) H) (R (g, 1) H') = dist H H' := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso]
    have h3 := dist_triangle4 (R (g, 1) H) (R (g, 1) H') H' H
    rw [hR', dist_comm H' H] at h3
    linarith
end Formalism.L2.SG.Pf
