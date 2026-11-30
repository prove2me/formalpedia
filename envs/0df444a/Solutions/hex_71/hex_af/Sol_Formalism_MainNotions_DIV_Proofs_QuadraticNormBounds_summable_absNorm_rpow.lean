-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.summable_absNorm_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:43.972795+00:00
-- url     : https://prove2.me/submissions/9aa642b7-a316-4f2d-a5f4-972dfd547263

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Theorems.hex_60.hex_f0.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_card_fib
import Theorems.hex_9f.hex_0d.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_lseries_summable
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
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
variable (K : Type) [Field K] [NumberField K]
namespace Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun w : HeightOneSpectrum (𝓞 K) => ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (-σ)) := by
  classical
  set c : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) with hc
  have hL := lseries_summable K hσ
  set a : ℕ → ℝ := fun k => ‖LSeries.term (fun n => ((c n : ℝ) : ℂ)) (σ : ℂ) k‖ with ha_def
  have ha : Summable a := hL.norm
  have ha_eq : ∀ k, k ≠ 0 → a k = c k * (k : ℝ) ^ (-σ) := by
    intro k hk
    simp only [ha_def, LSeries.term, hk, if_false]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk)]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
    simp [div_eq_mul_inv]
  refine summable_of_sum_le (fun w => by positivity) (c := ∑' k, a k) ?_
  intro u
  let N' : HeightOneSpectrum (𝓞 K) → ℕ := fun w => Ideal.absNorm w.asIdeal
  rw [← Finset.sum_fiberwise_of_maps_to (g := N') (t := u.image N')
    (fun w hw => Finset.mem_image_of_mem _ hw)]
  calc _ ≤ ∑ k ∈ u.image N', a k := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨w0, -, rfl⟩ := Finset.mem_image.1 hk
        have hk0 : N' w0 ≠ 0 := by
          simp only [N']; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w0.ne_bot
        rw [ha_eq _ hk0]
        rw [Finset.sum_congr rfl (g := fun _ => ((N' w0 : ℕ) : ℝ) ^ (-σ))
          (fun w hw => by show ((N' w : ℕ) : ℝ) ^ (-σ) = _; rw [(Finset.mem_filter.1 hw).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simp only [hc]
        rw [card_fib]
        exact_mod_cast Finset.card_le_card_of_injOn (fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal)
          (fun w hw => by
            have hw' : w ∈ u.filter (fun i => N' i = N' w0) := hw
            have hmem : w.asIdeal ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (N' w0)).toFinset := by
              rw [Set.Finite.mem_toFinset]; exact (Finset.mem_filter.1 hw').2
            exact hmem)
          (fun w1 _ w2 _ h => HeightOneSpectrum.ext h)
    _ ≤ ∑' k, a k := ha.sum_le_tsum _ (fun k _ => norm_nonneg _)
end Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
