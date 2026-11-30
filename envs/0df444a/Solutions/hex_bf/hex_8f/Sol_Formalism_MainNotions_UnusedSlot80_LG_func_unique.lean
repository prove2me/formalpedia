-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.func_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:57.044005+00:00
-- url     : https://prove2.me/submissions/6abcab73-c6ca-4636-bedb-3c4b6320323e

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_96.hex_3f.Thm_Formalism_MainNotions_UnusedSlot80_LG_cc_map
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (φ₀ : PowerSeries O →ₐ[O] PowerSeries O) (l : ℕ) (hl : 2 ≤ l)
    (hφ : φ₀ X = (1 + X) ^ l - 1) {U V : PowerSeries O}
    (h0U : constantCoeff U = 1) (h0V : constantCoeff V = 1) (h1 : coeff 1 U = coeff 1 V)
    (hU : φ₀ U = U ^ l) (hV : φ₀ V = V ^ l) : U = V := by
  have hW0 : constantCoeff ((1 + X) ^ l - 1 : PowerSeries O) = 0 := by simp
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr hW0
  have hq0 : constantCoeff q = (l : O) := by
    have e := congrArg (coeff 0 ∘ derivative O) hq
    simp only [Function.comp_apply, map_sub, derivative_pow, map_add, derivative_X, derivative_one,
      zero_add, mul_one, sub_zero, Derivation.leibniz, smul_eq_mul] at e
    simp at e
    exact e.symm
  have hφ0 : constantCoeff (φ₀ X) = 0 := by rw [hφ]; exact hW0
  have key : ∀ m : ℕ, X ^ (m + 2) ∣ U - V := by
    intro m
    induction m with
    | zero =>
      rw [X_pow_dvd_iff]
      intro k hk
      rcases k with _ | _ | k
      · rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0U, h0V,
          sub_self]
      · rw [map_sub, h1, sub_self]
      · omega
    | succ m ih =>
      obtain ⟨E, hE⟩ := ih
      have hS := geom_sum₂_mul U V l
      have e1 : φ₀ (U - V) = (X * q) ^ (m + 2) * φ₀ E := by
        rw [hE, map_mul, map_pow, hφ, hq]
      rw [map_sub, hU, hV, ← hS, hE] at e1
      have e2 : (∑ i ∈ Finset.range l, U ^ i * V ^ (l - 1 - i)) * E = q ^ (m + 2) * φ₀ E := by
        apply X_pow_mul_cancel (k := m + 2)
        rw [mul_pow] at e1
        linear_combination e1
      have e3 := congrArg constantCoeff e2
      rw [map_mul, map_mul, map_pow, cc_map φ₀ hφ0, hq0, map_sum] at e3
      simp only [map_mul, map_pow, h0U, h0V, one_pow, mul_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at e3
      have hne : ((l : O) ^ (m + 2) - l) ≠ 0 := by
        have : l ^ (m + 2) ≠ l := by
          have : l ^ 1 < l ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
          rw [pow_one] at this; omega
        intro h
        apply this
        exact_mod_cast sub_eq_zero.mp h
      have hE0 : constantCoeff E = 0 := by
        have : ((l : O) ^ (m + 2) - l) * constantCoeff E = 0 := by linear_combination -e3
        exact (mul_eq_zero.mp this).resolve_left hne
      obtain ⟨E', hE'⟩ := X_dvd_iff.mpr hE0
      exact ⟨E', by rw [hE, hE', pow_succ]; ring⟩
  ext k
  have := X_pow_dvd_iff.mp (key k) k (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this
end Formalism.MainNotions.UnusedSlot80.LG
