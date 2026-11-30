-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.beta_eq_lbeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:37.263577+00:00
-- url     : https://prove2.me/submissions/2ff8a245-4613-4db4-9d9b-5208b27300c6

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Theorems.hex_00.hex_a6.Thm_Formalism_MainNotions_RadialRuleConsequences_hsInner_smul_smul
import Theorems.hex_d4.hex_4e.Thm_Formalism_MainNotions_RadialRuleConsequences_hsInner_zero_left
import Theorems.hex_3a.hex_8a.Thm_Formalism_MainNotions_RadialRuleConsequences_weight_eq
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
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.RadialRuleConsequences
theorem _root_.solution (k0 r : ℕ) (hk : 0 < k0) (L : LocBessel (k0 + 1) r)
    (μsec : ℂ → Matrix (Fin (k0 + 1 + 1)) (Fin (k0 + 1 + 1)) ℂ) (hc : L.c = cStd)
    (F F' : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ → (L.Wq →L[ℂ] L.Wp)) :
    L.beta μsec F F' = lbeta (levOf L μsec) (haarOf L μsec) F F' := by
  have hJ : ∀ G : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ → (L.Wq →L[ℂ] L.Wp),
      besselJ (k0 + 1) r L.z L.z' cStd L.π L.π' L.μW L.μN L.μW' G = L.J G := by
    intro G; funext g; simp only [LocBessel.J, hc]
  let e : (Fin (r + 1) → ℂ) ≃ᵐ (Fin r → ℂ) × ℂ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) (Fin.last r)).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) (Fin.last r)).trans
      (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure (Fin r → ℂ))))
  have hex : ∀ x, e x = (cOf x, zOf x) := by
    intro x
    refine Prod.ext ?_ rfl
    funext a
    show x ((Fin.last r).succAbove a) = x a.castSucc
    rw [Fin.succAbove_last]
  unfold LocBessel.beta
  rw [← he.integral_comp' (g := fun p : (Fin r → ℂ) × ℂ =>
    (bcWeight (k0 + 1) r (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') p : ℂ) *
      hsInner (L.J F (bigCell (k0 + 1) r p.1 (μsec p.2))) (L.J F' (bigCell (k0 + 1) r p.1 (μsec p.2))))]
  show _ = ∫ x : Fin (r + 1) → ℂ, (((∏ a : Fin r, Complex.normSq (cOf x a))⁻¹ : ℝ) : ℂ) *
    hsInner (Wp := L.Wp) (Wq := L.Wq)
      (Btr (E := L.Wq →L[ℂ] L.Wp) (k0 + 1) r L.z L.z' μsec
        (besselJ (k0 + 1) r L.z L.z' cStd L.π L.π' L.μW L.μN L.μW' F) x)
      (Btr (E := L.Wq →L[ℂ] L.Wp) (k0 + 1) r L.z L.z' μsec
        (besselJ (k0 + 1) r L.z L.z' cStd L.π L.π' L.μW L.μN L.μW' F') x)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hex, hJ]
  by_cases hx : x ∈ BDom (k0 + 1) r L.z L.z'
  · simp only [Btr, if_pos hx]
    rw [hsInner_smul_smul, weight_eq k0 r _ _ x hx.1 hx.2]
    push_cast
    ring
  · simp only [Btr, if_neg hx, hsInner_zero_left, mul_zero]
    have hw : bcWeight (k0 + 1) r (Tz (k0 + 1) r L.z) (Tz (k0 + 1) r L.z') (cOf x, zOf x) = 0 := by
      unfold bcWeight
      split_ifs with h
      · rcases h.lt_or_eq with h' | h'
        ·
          have hO : x ∉ OmX (r + 1) := fun hO => hx ⟨hO, h'⟩
          simp only [OmX, Set.mem_ofPred_eq, not_forall, not_not] at hO
          obtain ⟨l, hl⟩ := hO
          have hTT : 0 < Tz (k0 + 1) r L.z * Tz (k0 + 1) r L.z' := mul_pos L.hz.2 L.hz'.2
          have hl' : l ≠ Fin.last r := by
            rintro rfl
            have : Complex.normSq (zOf x) = 0 := by simp [zOf, hl]
            linarith
          obtain ⟨a, rfl⟩ : ∃ a : Fin r, a.castSucc = l := ⟨l.castPred hl', Fin.castSucc_castPred l hl'⟩
          have : (∏ a : Fin r, ‖cOf x a‖ ^ (2 * (Mdim (k0 + 1) r a - 2))) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
            have : cOf x a = 0 := hl
            rw [this, norm_zero]
            refine zero_pow ?_
            have := a.isLt
            unfold Mdim; omega
          show (∏ a : Fin r, ‖cOf x a‖ ^ (2 * (Mdim (k0 + 1) r a - 2))) * _ = 0
          rw [this, zero_mul]
        · show _ * (Complex.normSq (zOf x) - _) ^ (k0 + 1 - 1) = 0
          rw [← h', sub_self, zero_pow (by omega), mul_zero]
      · rfl
    rw [hw]; simp
end Formalism.MainNotions.RadialRuleConsequences
