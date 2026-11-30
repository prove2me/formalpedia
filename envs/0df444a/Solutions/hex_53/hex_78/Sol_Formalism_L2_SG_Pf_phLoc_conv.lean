-- Prove2me | solution 1 for Formalism.L2.SG.Pf.phLoc_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:52:07.91577+00:00
-- url     : https://prove2.me/submissions/813e8e63-11c9-44dd-825f-f640cddde7aa

import Mathlib
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Definitions.hex_4a.hex_81.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjStarProj
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj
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
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.L2.SG.Pf
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ) (w : H) (d : ℝ)
    (hF : IsFdeg (Formalism.REAL.muG ε) σ d) (hw : ‖w‖ = 1) (y : Formalism.REAL.UJ ε) :
    ∫ g, phLoc (ε := ε) σ w d g * phLoc (ε := ε) σ w d (g⁻¹ * y) ∂(Formalism.REAL.muG ε) = phLoc (ε := ε) σ w d y := by
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hF.1.ne'
  have hww : ⟪w, w⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw]
    simp
  have hpt : ∀ g : Formalism.REAL.UJ ε, phLoc (ε := ε) σ w d g * phLoc (ε := ε) σ w d (g⁻¹ * y) =
      ((d : ℂ) * d) * (coefOn (ε := ε) σ w (σ (umat y) w) g * star (coefOn (ε := ε) σ w w g)) := by
    intro g
    have hsplit : σ (umat (g⁻¹ * y)) w = σ (umat g⁻¹) (σ (umat y) w) := by
      rw [show umat (g⁻¹ * y) = umat g⁻¹ * umat y from rfl, hU.1.2 _ (g⁻¹).2 _ y.2,
        ContinuousLinearMap.comp_apply]
    have hmul : umat g * umat g⁻¹ = 1 := by simp [umat]
    have key : ∀ x, σ (umat g) (σ (umat g⁻¹) x) = x := by
      intro x
      rw [← ContinuousLinearMap.comp_apply, ← hU.1.2 _ g.2 _ (g⁻¹).2, hmul, hU.1.1,
        ContinuousLinearMap.one_apply]
    let L : H →ₗᵢ[ℂ] H := ⟨(σ (umat g)).toLinearMap, hU.2.1 _ g.2⟩
    have hin : ⟪w, σ (umat (g⁻¹ * y)) w⟫_ℂ = ⟪σ (umat g) w, σ (umat y) w⟫_ℂ := by
      rw [hsplit]
      have h1 : ⟪L w, L (σ (umat g⁻¹) (σ (umat y) w))⟫_ℂ = ⟪w, σ (umat g⁻¹) (σ (umat y) w)⟫_ℂ :=
        L.inner_map_map _ _
      have h2 : L (σ (umat g⁻¹) (σ (umat y) w)) = σ (umat y) w := key _
      rw [h2] at h1
      exact h1.symm
    show (d : ℂ) * star ⟪w, σ (umat g) w⟫_ℂ * ((d : ℂ) * star ⟪w, σ (umat (g⁻¹ * y)) w⟫_ℂ) =
      ((d : ℂ) * d) * (⟪σ (umat y) w, σ (umat g) w⟫_ℂ * star ⟪w, σ (umat g) w⟫_ℂ)
    rw [hin, ← inner_conj_symm (σ (umat y) w) (σ (umat g) w), starRingEnd_apply]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    (hF.2 w (σ (umat y) w) w w).2, hww, one_mul]
  show (d : ℂ) * d * (⟪σ (umat y) w, w⟫_ℂ / d) = (d : ℂ) * star ⟪w, σ (umat y) w⟫_ℂ
  rw [← inner_conj_symm (σ (umat y) w) w, starRingEnd_apply]
  first
  | (field_simp; done)
  | (field_simp; ring)
end Formalism.L2.SG.Pf
