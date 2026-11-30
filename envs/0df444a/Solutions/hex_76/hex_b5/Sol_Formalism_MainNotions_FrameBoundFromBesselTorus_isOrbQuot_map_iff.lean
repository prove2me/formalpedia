-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.isOrbQuot_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:40.744829+00:00
-- url     : https://prove2.me/submissions/d0dc2208-4e4f-496a-ae3f-af9a64143506

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
import Theorems.hex_93.hex_e5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_ofReal_ne_zero_of_pos
import Theorems.hex_e0.hex_35.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_stabAct_phiP
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_a2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cjE_coe
import Theorems.hex_3b.hex_69.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_phiE_coe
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (L L₁ : LocBessel k r)
    (hP : pairMeas L₁ = (pairMeas L).map (phiP k r κ τ))
    (g : Mx k r) (μR : Measure (Mt k r)) (ν : Measure (PairSp k r)) {α : ℝ} (hα : 0 < α) :
    IsOrbQuot L₁ (cj k r κ τ g) (ENNReal.ofReal α • μR.map (cjT k r κ τ))
        ((ENNReal.ofReal α)⁻¹ • ν.map (phiP k r κ τ)) ↔ IsOrbQuot L g μR ν := by
  have ha0 := ofReal_ne_zero_of_pos hα
  have hat : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ f : PairSp k r → ENNReal,
      ∫⁻ x, (∫⁻ a, f (stabAct (cj k r κ τ g) (Matrix.of a) x) ∂(ENNReal.ofReal α • μR.map (cjT k r κ τ)))
        ∂((ENNReal.ofReal α)⁻¹ • ν.map (phiP k r κ τ)) =
      ∫⁻ x, (∫⁻ a, f (phiP k r κ τ (stabAct g (Matrix.of a) x)) ∂μR) ∂ν := by
    intro f
    have inner : ∀ x, ∫⁻ a, f (stabAct (cj k r κ τ g) (Matrix.of a) x)
        ∂(ENNReal.ofReal α • μR.map (cjT k r κ τ)) =
        ENNReal.ofReal α * ∫⁻ a, f (stabAct (cj k r κ τ g) (cj k r κ τ (Matrix.of a)) x) ∂μR := by
      intro x
      rw [lintegral_smul_measure, smul_eq_mul, ← cjE_coe hκ hτ, lintegral_map_equiv]
      rfl
    simp_rw [inner]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ hat, ← mul_assoc,
      ENNReal.inv_mul_cancel ha0 hat, one_mul, ← phiE_coe hκ hτ, lintegral_map_equiv]
    simp only [phiE_coe, stabAct_phiP hκ hτ]
  have hs : ∀ y, (phiE hκ hτ).symm (phiP k r κ τ y) = y := fun y => (phiE hκ hτ).symm_apply_apply y
  unfold IsOrbQuot
  rw [hP]
  constructor
  · intro h f hf
    have h1 := h (f ∘ (phiE hκ hτ).symm) (hf.comp (phiE hκ hτ).symm.measurable)
    rw [key (f ∘ (phiE hκ hτ).symm)] at h1
    rw [← phiE_coe hκ hτ, lintegral_map_equiv] at h1
    simp only [Function.comp_apply, phiE_coe, hs] at h1
    exact h1
  · intro h f hf
    rw [key f, ← phiE_coe hκ hτ, lintegral_map_equiv]
    exact h (fun y => f (phiE hκ hτ y)) (hf.comp (phiE hκ hτ).measurable)
end Formalism.MainNotions.FrameBoundFromBesselTorus
