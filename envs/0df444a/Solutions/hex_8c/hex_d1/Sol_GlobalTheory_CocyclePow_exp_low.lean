-- Prove2me | solution 1 for GlobalTheory.CocyclePow.exp_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:16.738544+00:00
-- url     : https://prove2.me/submissions/d70e7b33-6420-45a0-82df-98a36637ecec

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Theorems.hex_b7.hex_05.Thm_GlobalTheory_CocyclePow_coeff_pow_mem
import Theorems.hex_81.hex_58.Thm_GlobalTheory_CocyclePow_exp_coeff_split
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_89.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RawChart_sum_mem
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_0b.hex_94.Thm_GlobalTheory_PlaceProj_IsLim_range
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C R : Type} [Field C] [CommRing R] [Algebra C R]
namespace GlobalTheory.CocyclePow
theorem _root_.solution [CharZero C] (S : Subring R) {l : ℕ} (hl : l.Prime)
    (hS : ∀ u : ℕ, ¬ l ∣ u → ∀ x ∈ S, (u : C)⁻¹ • x ∈ S) (G : PowerSeries R) (h0 : PowerSeries.constantCoeff G = 0)
    (hA : ∀ n, ∑ k ∈ Finset.range (n + 1), ((k.factorial : C))⁻¹ • PowerSeries.coeff n (G ^ k) ∈ S) :
    PowerSeries.coeff 1 G ∈ S ∧
      ∃ s ∈ S, PowerSeries.coeff 1 G ^ l - (l : C) • PowerSeries.coeff l G = (l : C) • s := by
  obtain ⟨G, rfl⟩ := PowerSeries.X_dvd_iff.2 h0
  have hfac : ∀ k < l, ¬ l ∣ k.factorial := fun k hk h => absurd ((hl.dvd_factorial).1 h) (by omega)
  have low : ∀ n, n + 1 < l → PowerSeries.coeff n G ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h := hA (n + 1)
      rw [exp_coeff_split] at h
      refine (add_mem_cancel_left (sum_mem fun k hk => ?_)).1 h
      have hk' := Finset.mem_range.1 hk
      exact hS _ (hfac _ (by omega)) _
        (coeff_pow_mem S G (n - (k + 1)) (fun i hi => ih i (by omega) (by omega)) _ _ le_rfl)
  have e1 : PowerSeries.coeff 0 G ∈ S := by
    have h := hA (0 + 1)
    rw [exp_coeff_split] at h
    simpa using h
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have h := hA (m + 1 + 1)
  rw [exp_coeff_split, Finset.sum_range_succ, add_assoc] at h
  have h2 := (add_mem_cancel_left (sum_mem fun k hk => by
    have hk' := Finset.mem_range.1 hk
    exact hS _ (hfac _ (by omega)) _
      (coeff_pow_mem S G (m + 1 - (k + 1)) (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact e1
        · exact low i (by omega)) _ _ le_rfl))).1 h
  rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow] at h2
  have c1 : PowerSeries.coeff 1 (PowerSeries.X * G) = PowerSeries.constantCoeff G := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact PowerSeries.coeff_succ_X_mul 0 G
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at e1
  rw [c1, PowerSeries.coeff_succ_X_mul]
  refine ⟨e1, ?_⟩
  obtain ⟨w, hw⟩ : m + 2 ∣ (m + 1).factorial + 1 := by
    haveI := Fact.mk hl
    rw [← ZMod.natCast_eq_zero_iff]
    have := ZMod.wilsons_lemma (m + 2)
    push_cast
    rw [show m + 2 - 1 = m + 1 from rfl] at this
    rw [this]; ring
  have hwC : ((m + 1).factorial : C) + 1 = ((m + 2 : ℕ) : C) * w := by exact_mod_cast hw
  refine ⟨_, sub_mem (nsmul_mem (hS _ (hfac (m + 1) (by omega)) _ (pow_mem e1 (m + 2))) w) h2, ?_⟩
  have hu : ((m + 1).factorial : C) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hl0 : ((m + 2 : ℕ) : C) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hf : ((m + 2).factorial : C) = ((m + 2 : ℕ) : C) * (m + 1).factorial := by
    rw [Nat.factorial_succ (m + 1)]; push_cast; ring
  rw [← Nat.cast_smul_eq_nsmul C, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, hf]
  have k1 : ((m + 2 : ℕ) : C) * w * ((m + 1).factorial : C)⁻¹ =
      1 + ((m + 2 : ℕ) : C) * (((m + 2 : ℕ) : C) * (m + 1).factorial)⁻¹ := by
    rw [← hwC]; field_simp
  rw [k1, add_smul, one_smul]
  abel
end GlobalTheory.CocyclePow
