-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.aut_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:03:36.497775+00:00
-- url     : https://prove2.me/submissions/3f66769e-94fe-4c7c-b7d5-d4747c3f0882

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_ee.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_LG_algHom_eq_subst
import Theorems.hex_c7.hex_68.Thm_Formalism_MainNotions_UnusedSlot80_LG_taylor2
import Theorems.hex_72.hex_d7.Thm_Formalism_MainNotions_UnusedSlot80_LG_coeff_bs
import Theorems.hex_be.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_LG_phi_pow_bs
import Theorems.hex_b9.hex_ef.Thm_Formalism_MainNotions_UnusedSlot80_LG_phi_pow_X
import Theorems.hex_0f.hex_4c.Thm_Formalism_MainNotions_UnusedSlot80_LG_aut_eq_bs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
variable (φ₀ τ : PowerSeries O →ₐ[O] PowerSeries O) (l : ℕ) (hl : 2 ≤ l)
  (hφ : φ₀ X = (1 + X) ^ l - 1)
include hl hφ
variable (hcomm : ∀ a, φ₀ (τ a) = τ (φ₀ a)) (h0 : constantCoeff (τ X) = 0)
include hcomm h0
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (c m : R) (k : ℕ) (hc : c = 1 + (l : R) ^ k * m)
    (h1 : coeff 1 (τ X) = algebraMap R O c) :
    (∀ f, ∃ H, τ f - f = ((1 + X) ^ (l ^ k) - 1) * H) ∧
    (∀ P Rr : PowerSeries O, P * Rr = (1 + X) ^ (l ^ k) - 1 →
      ∃ H, τ P - algebraMap O (PowerSeries O) (algebraMap R O c) * P = P ^ 2 * H) := by
  set Z : PowerSeries O := (1 + X) ^ (l ^ k) - 1 with hZdef
  set M : PowerSeries O := algebraMap O (PowerSeries O) (algebraMap R O m) with hM
  have hτX := aut_eq_bs φ₀ τ l hl hφ hcomm h0 c h1
  have hB1 : binomialSeries O (1 : R) = 1 + X := by
    have := binomialSeries_nat (A := O) (R := R) 1
    rw [Nat.cast_one, pow_one] at this; exact this
  obtain ⟨E, hE⟩ : X ^ 2 ∣ binomialSeries O m - 1 - M * X := by
    rw [X_pow_dvd_iff]
    intro j hj
    rcases j with _ | _ | j
    · simp [hM]
    · show coeff 1 (binomialSeries O m - 1 - M * X) = 0
      rw [map_sub, map_sub, coeff_bs, Ring.choose_one_right, coeff_one, if_neg one_ne_zero, hM,
        ← Algebra.smul_def, map_smul, coeff_one_X, smul_eq_mul, mul_one]
      ring
    · omega
  have hBm : (φ₀ ^ k) (binomialSeries O m) = 1 + M * Z + Z ^ 2 * (φ₀ ^ k) E := by
    have e : binomialSeries O m = 1 + M * X + X ^ 2 * E := by rw [← hE]; ring
    rw [e, map_add, map_add, map_mul, map_mul, map_pow, map_one, phi_pow_X φ₀ l hl hφ, hM, AlgHom.commutes]
  set E' := (φ₀ ^ k) E
  set D := τ X - X with hDdef
  have hD : D = (1 + X) * (M * Z + Z ^ 2 * E') := by
    have : τ X = binomialSeries O c - 1 := by rw [← hτX]; ring
    rw [hDdef, this, hc, binomialSeries_add, hB1, ← phi_pow_bs φ₀ l hl hφ k m, hBm]
    ring
  have hD0 : constantCoeff D = 0 := by rw [hDdef, map_sub, h0, constantCoeff_X, sub_zero]
  have hτf : ∀ f, ∃ Q, τ f = f + D * derivative O f + D ^ 2 * Q := by
    intro f
    obtain ⟨Q, hQ⟩ := taylor2 f D hD0
    exact ⟨Q, by rw [algHom_eq_subst τ h0, show τ X = X + D by rw [hDdef]; ring, hQ]⟩
  refine ⟨fun f => ?_, fun P Rr hPR => ?_⟩
  · obtain ⟨Q, hQ⟩ := hτf f
    exact ⟨(1 + X) * (M + Z * E') * (derivative O f + D * Q), by rw [hQ, hD]; ring⟩
  · obtain ⟨Q, hQ⟩ := hτf P
    have hN : 1 ≤ l ^ k := Nat.one_le_pow _ _ (by omega)
    have hL : (1 + X) * (P * derivative O Rr + Rr * derivative O P) =
        ((l ^ k : ℕ) : PowerSeries O) * (1 + P * Rr) := by
      have e : derivative O (P * Rr) = P * derivative O Rr + Rr * derivative O P := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h1' : (1 + X : PowerSeries O) * (1 + X) ^ (l ^ k - 1) = (1 + X) ^ (l ^ k) := by
        rw [← pow_succ']; congr 1; omega
      rw [← e, hPR, hZdef]
      simp only [map_sub, derivative_pow, map_add, derivative_X, derivative_one, zero_add, mul_one,
        sub_zero]
      rw [← h1']; ring
    have hcc : algebraMap O (PowerSeries O) (algebraMap R O c) = 1 + ((l ^ k : ℕ) : PowerSeries O) * M := by
      rw [hc, map_add, map_mul, map_pow, map_natCast, map_one, map_add, map_one, map_mul, map_pow,
        map_natCast, hM]; push_cast; ring
    rw [← hPR] at hD
    refine ⟨((l ^ k : ℕ) : PowerSeries O) * M * Rr - (1 + X) * M * derivative O Rr +
      (1 + X) * Rr ^ 2 * E' * derivative O P + (1 + X) ^ 2 * (M + P * Rr * E') ^ 2 * Rr ^ 2 * Q, ?_⟩
    linear_combination hQ - P * hcc + (derivative O P + (D + (1 + X) * (M * (P * Rr) + (P * Rr) ^ 2 * E')) * Q) * hD + (M * P) * hL
end Formalism.MainNotions.UnusedSlot80.LG
