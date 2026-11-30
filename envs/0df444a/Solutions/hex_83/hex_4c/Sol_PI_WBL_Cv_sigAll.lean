-- Prove2me | solution 1 for PI.WBL.Cv.sigAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:59:18.309053+00:00
-- url     : https://prove2.me/submissions/d98eee3b-33f2-410a-9c28-28179fcf56c2

import Definitions.hex_40.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SfiniteMuN
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
namespace PI.WBL.Cv
theorem _root_.solution : SigAll := by
  intro k r ε lam H _ _ σ hσ
  obtain ⟨P, ⟨⟨-, hPJ⟩, hPu⟩, hDS⟩ := hσ
  obtain ⟨-, -, ⟨⟨h1, hmul⟩, hnorm, -⟩, -⟩ := hDS
  have hQ1 : Pᴴ * P = 1 := by
    first
    | exact Unitary.star_mul_self_of_mem hPu
    | exact Matrix.mem_unitaryGroup_iff'.mp hPu
    | exact hPu.1
  have hQ2 : P * Pᴴ = 1 := by
    first
    | exact Unitary.mul_star_self_of_mem hPu
    | exact Matrix.mem_unitaryGroup_iff.mp hPu
    | exact hPu.2
  have hinv : P⁻¹ = Pᴴ := Matrix.inv_eq_left_inv hQ1
  have hQ1' : ∀ x : Mx k r, Pᴴ * (P * x) = x := fun x => by rw [← mul_assoc, hQ1, one_mul]
  have hQ2' : ∀ x : Mx k r, P * (Pᴴ * x) = x := fun x => by rw [← mul_assoc, hQ2, one_mul]
  have hc : ∀ h : Mx k r, P⁻¹ * (P * h * Pᴴ) * P = h := fun h => by
    simp only [hinv, mul_assoc, hQ1', hQ1, mul_one]
  have hc2 : ∀ a b : Mx k r, P⁻¹ * (P * a * Pᴴ * (P * b * Pᴴ)) * P = a * b := fun a b => by
    simp only [hinv, mul_assoc, hQ1', hQ1, mul_one]
  have hmem : ∀ a ∈ UH (Hpk k r), P * a * Pᴴ ∈ UJset ε := by
    intro a ha
    have ha' : aᴴ * Hpk k r * a = Hpk k r := ha
    show (P * a * Pᴴ)ᴴ * Formalism.REAL.Jm ε * (P * a * Pᴴ) = Formalism.REAL.Jm ε
    calc (P * a * Pᴴ)ᴴ * Formalism.REAL.Jm ε * (P * a * Pᴴ)
        = P * (aᴴ * (Pᴴ * Formalism.REAL.Jm ε * P) * a) * Pᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
      _ = P * (Pᴴ * Formalism.REAL.Jm ε * P) * Pᴴ := by rw [hPJ, ha']
      _ = Formalism.REAL.Jm ε := by simp only [mul_assoc, hQ2, mul_one, hQ2']
  have h1' : σ (P⁻¹ * 1 * P) = 1 := h1
  have hmul' : ∀ x ∈ UJset ε, ∀ y ∈ UJset ε,
      σ (P⁻¹ * (x * y) * P) = (σ (P⁻¹ * x * P)).comp (σ (P⁻¹ * y * P)) := hmul
  have hnorm' : ∀ g ∈ UJset ε, ∀ v : H, ‖σ (P⁻¹ * g * P) v‖ = ‖v‖ := hnorm
  refine ⟨?_, fun a ha b hb => ?_, fun a ha x => ?_⟩
  · rwa [mul_one, hinv, hQ1] at h1'
  · have e := hmul' _ (hmem a ha) _ (hmem b hb)
    rwa [hc2, hc, hc] at e
  · have e := hnorm' _ (hmem a ha) x
    rwa [hc] at e
end PI.WBL.Cv
