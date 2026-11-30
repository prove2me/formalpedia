-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.ChainPf.Cdc.dCinCE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:13:37.211076+00:00
-- url     : https://prove2.me/submissions/4df60b38-f252-4119-88b2-c70589076872

import Definitions.hex_58.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCdc
import Definitions.hex_c5.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCdcB
import Theorems.hex_ed.hex_2a.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_hb_conj_back
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_8b.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_basis_inv
import Theorems.hex_a3.hex_e5.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_dFr_conj
import Theorems.hex_e5.hex_ff.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_eps_rho_inv
import Theorems.hex_49.hex_2e.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_fderiv_right
import Theorems.hex_cc.hex_70.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_hb_herm
import Theorems.hex_50.hex_41.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_isOpen_GLs
import Theorems.hex_dc.hex_80.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_mem_GLs_mul
import Theorems.hex_23.hex_37.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_mulLRL_apply
import Theorems.hex_17.hex_a6.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_mulRL_apply
import Theorems.hex_a5.hex_93.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_rho_mul_inv
import Theorems.hex_2b.hex_2e.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_unit_mem
import Theorems.hex_17.hex_3e.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Cdc_unit_star_mul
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
attribute [local simp] PositivityTheory.RgBcC.LfSt.ChainPf.Cdc.mulLRL_apply
attribute [local simp] PositivityTheory.RgBcC.LfSt.ChainPf.Cdc.mulRL_apply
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
open Matrix Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Cdc
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt.ChainPf.Cdc
theorem _root_.solution : DCinCE := by
  intro n lam E Fr ε ι S Γ T hD f hf
  obtain ⟨hs, heq⟩ := hf
  have hdiff : ∀ x ∈ GLs n, DifferentiableAt ℝ f x := fun x hx =>
    (hs.differentiableOn (by simp)).differentiableAt (isOpen_GLs.mem_nhds hx)
  refine ⟨?_, ?_⟩
  · have hfa := contDiffOn_fderivWithin_apply (m := ∞) hs isOpen_GLs.uniqueDiffOn (le_of_eq rfl)
    unfold DC
    refine ContDiffOn.sum fun p _ => ?_
    have h1 : ContDiffOn ℝ ∞ (fun x => Rd (hb p) f x) (GLs n) := by
      refine (hfa.comp (contDiffOn_id.prodMk (mulRL (hb p)).contDiff.contDiffOn)
        (fun x hx => ⟨hx, Set.mem_univ _⟩)).congr fun x hx => ?_
      show fderiv ℝ f x (x * hb p) = fderivWithin ℝ f (GLs n) x (mulRL (hb p) x)
      rw [fderivWithin_of_isOpen isOpen_GLs hx, mulRL_apply]
    have h2 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ Fr 1 (hb p) (f x)) (GLs n) :=
      ((fderiv ℝ Fr 1 (hb p)).restrictScalars ℝ).contDiff.comp_contDiffOn hs
    exact ((ε (hb p)).restrictScalars ℝ).contDiff.comp_contDiffOn (h1.add h2)
  · intro g hg k
    have hgk : g * k.1 ∈ GLs n := mem_GLs_mul hg (unit_mem k)
    have hRd : ∀ X : Mat n, Rd X f (g * k.1) = E.ρ k⁻¹ (Rd (k.1 * X * (k.1)ᴴ) f g) := by
      intro X
      have hev : (fun y : Mat n => f (y * k.1)) =ᶠ[nhds g]
          fun y => ((E.ρ k⁻¹).restrictScalars ℝ) (f y) := by
        filter_upwards [isOpen_GLs.mem_nhds hg] with y hy
        simpa using heq y hy k
      have h := fderiv_right f k.1 g _ (hdiff _ hgk) (hdiff _ hg) hev (g * (k.1 * X * (k.1)ᴴ))
      have hm : g * (k.1 * X * (k.1)ᴴ) * k.1 = g * k.1 * X := by
        simp only [Matrix.mul_assoc, unit_star_mul, Matrix.mul_one]
      show fderiv ℝ f (g * k.1) (g * k.1 * X) = E.ρ k⁻¹ (fderiv ℝ f g (g * (k.1 * X * (k.1)ᴴ)))
      rw [← hm]
      simpa using h
    have hv : ∀ v, E.ρ k (E.ρ k⁻¹ v) = v := by
      intro v
      rw [← ContinuousLinearMap.mul_apply, rho_mul_inv]
      rfl
    have hdF : ∀ (X : Mat n) (v : E.V), (fderiv ℝ Fr 1 X) (E.ρ k⁻¹ v)
        = E.ρ k⁻¹ (fderiv ℝ Fr 1 (k.1 * X * (k.1)ᴴ) v) := by
      intro X v
      have h := dFr_conj hD k (k.1 * X * (k.1)ᴴ)
      rw [hb_conj_back k X] at h
      rw [h, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hv]
    have heps : ∀ (X : Mat n), IsHermitian X → ∀ w,
        ε X (E.ρ k⁻¹ w) = E.ρ k⁻¹ (ε (k.1 * X * (k.1)ᴴ) w) := by
      intro X hX w
      rw [← ContinuousLinearMap.mul_apply, eps_rho_inv hD k X hX, ContinuousLinearMap.mul_apply]
    let B : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] E.V :=
      LinearMap.mk₂ ℝ (fun Y Z => ε Y (Rd Z f g + fderiv ℝ Fr 1 Z (f g)))
        (by
          intro a b c
          simp only [map_add, ContinuousLinearMap.add_apply]
          abel)
        (by intro c a b; simp only [map_smul, ContinuousLinearMap.smul_apply])
        (by
          intro a b c
          simp only [Rd, Matrix.mul_add, map_add, ContinuousLinearMap.add_apply]
          abel)
        (by
          intro c a b
          simp only [Rd, Matrix.mul_smul, map_smul, ContinuousLinearMap.smul_apply]
          rw [← smul_add]
          exact (ε a).map_smul_of_tower c _)
    have key := basis_inv B k
    unfold DC
    rw [heq g hg k]
    calc ∑ p : Fin n × Fin n, ε (hb p) (Rd (hb p) f (g * k.1) + fderiv ℝ Fr 1 (hb p) (E.ρ k⁻¹ (f g)))
        = ∑ p : Fin n × Fin n, E.ρ k⁻¹ (B (k.1 * hb p * (k.1)ᴴ) (k.1 * hb p * (k.1)ᴴ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hRd, hdF, ← map_add, heps _ (hb_herm p)]
          rfl
      _ = E.ρ k⁻¹ (∑ p : Fin n × Fin n, B (hb p) (hb p)) := by rw [← map_sum, key]
      _ = _ := rfl
end PositivityTheory.RgBcC.LfSt.ChainPf.Cdc
