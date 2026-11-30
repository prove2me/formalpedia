-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.isRootMeas_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:44.672765+00:00
-- url     : https://prove2.me/submissions/d4690f8e-1176-4bc4-acae-014515e1aa93

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
import Theorems.hex_93.hex_e5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ofReal_ne_zero_of_pos
import Theorems.hex_36.hex_8c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_map_scC_volume
import Theorems.hex_ab.hex_9d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_rootCoords
import Theorems.hex_18.hex_59.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ar1
import Theorems.hex_15.hex_e2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ar2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_a2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cjE_coe
import Theorems.hex_fc.hex_c1.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mem_RStab_iff
import Theorems.hex_08.hex_1c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_rootCoords_cjT
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (L L₁ : LocBessel k r) (hz₁ : L₁.z = (τ : ℂ) • L.z)
    (hc₁ : L₁.c = (κ : ℂ) * L.c) (γ : Point ℂ (r + 1)) (g : Mx k r) (μR : Measure (Mt k r)) :
    IsRootMeas L₁ γ (cj k r κ τ g) (ENNReal.ofReal (alphaPt κ τ γ) • μR.map (cjT k r κ τ)) ↔
      IsRootMeas L γ g μR := by
  have hz := L.hz.1
  obtain ⟨lam, hlam_def⟩ : ∃ lam : rootPat γ → ℝ, lam = fun p => tF r κ τ p.1.2.val / tF r κ τ p.1.1.val :=
    ⟨_, rfl⟩
  have hlam : ∀ p, 0 < lam p := fun p => by
    rw [hlam_def]; exact div_pos (tF_pos hκ hτ _) (tF_pos hκ hτ _)
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ∏ p, lam p ^ 2 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hB_def]; exact Finset.prod_pos fun p _ => pow_pos (hlam p) 2
  have hA : alphaPt κ τ γ = κ ^ (rootPat γ).card * B := by
    rw [hB_def, hlam_def]; unfold alphaPt; rw [← Finset.prod_coe_sort]
  have hApos : 0 < alphaPt κ τ γ := by rw [hA]; exact mul_pos (pow_pos hκ _) hB
  have hκn : κ ^ (rootPat γ).card ≠ 0 := pow_ne_zero _ hκ.ne'
  obtain ⟨D, hD⟩ : ∃ D : (rootPat γ → ℂ) → (rootPat γ → ℂ), D = fun v p => ((lam p : ℝ) : ℂ) * v p := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : (rootPat γ → ℂ) → (rootPat γ → ℂ), D' = fun v p => (((lam p)⁻¹ : ℝ) : ℂ) * v p :=
    ⟨_, rfl⟩
  have hDm : Measurable D := by
    rw [hD]; exact (continuous_pi fun p => continuous_const.mul (continuous_apply p)).measurable
  have hD'm : Measurable D' := by
    rw [hD']; exact (continuous_pi fun p => continuous_const.mul (continuous_apply p)).measurable
  have hDD : D' ∘ D = id := by
    funext v p
    rw [hD, hD']
    show (((lam p)⁻¹ : ℝ) : ℂ) * (((lam p : ℝ) : ℂ) * v p) = v p
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hlam p).ne', Complex.ofReal_one, one_mul]
  have hRc := (continuous_rootCoords (k := k) (r := r) L.z γ).measurable
  have hcomp : rootCoords k r ((τ : ℂ) • L.z) γ ∘ cjT k r κ τ = D ∘ rootCoords k r L.z γ :=
    funext fun x => funext fun p => by rw [hD, hlam_def]; exact rootCoords_cjT hκ hτ hz γ x p
  have hmap : (ENNReal.ofReal (alphaPt κ τ γ) • μR.map (cjT k r κ τ)).map (rootCoords k r ((τ : ℂ) • L.z) γ) =
      ENNReal.ofReal (alphaPt κ τ γ) • (μR.map (rootCoords k r L.z γ)).map D := by
    rw [Measure.map_smul, Measure.map_map (continuous_rootCoords _ γ).measurable measurable_cjT, hcomp,
      ← Measure.map_map hDm hRc]
  have hnorm : (‖(κ : ℂ) * L.c‖ / (2 * Real.pi)) ^ (rootPat γ).card =
      κ ^ (rootPat γ).card * (‖L.c‖ / (2 * Real.pi)) ^ (rootPat γ).card := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_div_assoc, mul_pow]
  have hB' : ∏ p, ((lam p)⁻¹) ^ 2 = B⁻¹ := by
    rw [hB_def, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => inv_pow _ _
  have hC0 : 0 ≤ (‖L.c‖ / (2 * Real.pi)) ^ (rootPat γ).card := by positivity
  have hvolD : (volume : Measure (rootPat γ → ℂ)).map D = ENNReal.ofReal B⁻¹ • volume := by
    rw [hD, map_scC_volume lam (fun p => (hlam p).ne'), ← hB_def]
  have hvolD' : (volume : Measure (rootPat γ → ℂ)).map D' = ENNReal.ofReal B • volume := by
    rw [hD', map_scC_volume (fun p => (lam p)⁻¹) (fun p => inv_ne_zero (hlam p).ne'), hB', inv_inv]
  unfold IsRootMeas
  rw [hz₁, hc₁]
  apply and_congr
  · rw [Measure.smul_apply, smul_eq_mul, ← cjE_coe hκ hτ, MeasurableEquiv.map_apply, mul_eq_zero]
    have hset : (cjE hκ hτ) ⁻¹' {x : Mt k r | Matrix.of x ∉ RStab k r (cj k r κ τ g)} =
        {x : Mt k r | Matrix.of x ∉ RStab k r g} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, cjE_coe, of_cjT, cj_mem_RStab_iff hκ hτ]
    rw [hset]
    exact or_iff_right (ofReal_ne_zero_of_pos hApos)
  · rw [hmap, hnorm]
    constructor
    · intro h
      have h2 : (μR.map (rootCoords k r L.z γ)).map D = (ENNReal.ofReal (alphaPt κ τ γ))⁻¹ •
          ENNReal.ofReal (κ ^ (rootPat γ).card * (‖L.c‖ / (2 * Real.pi)) ^ (rootPat γ).card) • volume := by
        rw [← h, smul_smul, ENNReal.inv_mul_cancel (ofReal_ne_zero_of_pos hApos) ENNReal.ofReal_ne_top,
          one_smul]
      have hX : μR.map (rootCoords k r L.z γ) = ((μR.map (rootCoords k r L.z γ)).map D).map D' := by
        rw [Measure.map_map hD'm hDm, hDD, Measure.map_id]
      rw [hX, h2, Measure.map_smul, Measure.map_smul, hvolD', smul_smul, smul_smul]
      congr 1
      rw [← ENNReal.ofReal_inv_of_pos hApos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hApos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hApos.le) (mul_nonneg (pow_nonneg hκ.le _) hC0)), hA]
      congr 1
      exact ar1 hκn hB.ne'
    · intro h
      rw [h, Measure.map_smul, hvolD, smul_smul, smul_smul]
      congr 1
      rw [← ENNReal.ofReal_mul hApos.le, ← ENNReal.ofReal_mul (mul_nonneg hApos.le hC0), hA]
      congr 1
      exact ar2 hB.ne'
end Formalism.MainNotions.FrameBoundFromBesselTorus
