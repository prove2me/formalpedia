-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.brDIG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:18:00.461013+00:00
-- url     : https://prove2.me/submissions/8e8eb009-bec1-4fd3-915e-5d31f58e06b8

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_76.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_UnitLevelOne
import Theorems.hex_a3.hex_4e.Thm_Formalism_MainNotions_PlaneGram_vQ_rat_ge
import Theorems.hex_92.hex_f5.Thm_Formalism_MainNotions_PlaneGram_vQ_rat_nonneg
import Theorems.hex_42.hex_03.Thm_Formalism_MainNotions_PlaneGram_vQ_rat_unit
import Theorems.hex_5a.hex_30.Thm_Formalism_MainNotions_PlaneGram_unit_level_one
import Theorems.hex_be.hex_c5.Thm_Formalism_MainNotions_PlaneGram_unit_at_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_e2.hex_48.Thm_Formalism_MainNotions_G_GLWeightTheory_lemma_five_two_first_holds
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution [CharZero (G.KK O)] (D : Formalism.BasicNotions.D7) (S : G.UniformizedDVR p O) {n' : ℕ} (hG : G.AdmissibleDVR p n' O)
    (h5 : PlaneGramData.FactorialDigitSplitAtRing p O) : DIG (G.KK O) (vQ p S) p := by
  classical
  intro _ τ _ r g
  have hp := hG.prime
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hA, hB⟩ := (G.GLWeightTheory.lemma_five_two_first_holds D) p hp hG.five_le
  refine ⟨fun t ρ n => (((∏ a, ((ρ a).factorial : ℚ)) * ((p ^ g t).factorial : ℚ) ^ n : ℚ) : G.KK O),
    fun t ρ β => ((PlaneGramData.gamDig (p ^ g t) ρ β : ℚ) : G.KK O), ?_, ?_⟩
  · intro t ρ hρ
    obtain ⟨h1, h2, -⟩ := h5 (g t) r ρ hρ
    refine ⟨fun n => ?_, fun β => ⟨vQ_rat_unit hp S _ (h2 β).1 (h2 β).2, ?_⟩⟩
    · rw [Rat.cast_ne_zero]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast Nat.factorial_ne_zero _)
        (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero _))
    · have := congrArg (fun x : ℚ => (x : G.KK O)) (h1 β)
      push_cast at this ⊢
      rw [this]
  · intro ρ hρ c _ ε hε
    set tt : τ × Fin r → ℕ := fun k => g k.1 - 1 with htt
    set rh : τ × Fin r → ℕ := fun k => ρ k.1 k.2 with hrh'
    have hlev : ∀ k : τ × Fin r, g k.1 ≠ 0 → tt k + 1 = g k.1 := by
      intro k h0; simp only [htt]; omega
    have hrh : ∀ k, rh k < p ^ (tt k + 1) := by
      intro k
      have h := hρ k.1 k.2
      by_cases h0 : g k.1 = 0
      · rw [h0, pow_zero] at h
        exact lt_of_lt_of_le h (Nat.one_le_pow _ _ hp.pos)
      · rw [hlev k h0]; exact h
    obtain ⟨-, -, hQ⟩ := hB (τ × Fin r) tt rh hrh
    obtain ⟨T, q, hT, hq⟩ := hQ (decide (ε = -1)) c
    set ze : (τ × Fin r → ℕ) → (τ × Fin r → ℕ) := fun β k => if g k.1 = 0 then 0 else β k with hze
    have hquot : ∀ e' : τ × Fin r → ℕ,
        ((∏ k, (((rh k + p ^ (tt k + 1) * e' k).factorial : ℕ) : ℚ)) /
          (∏ k, ((rh k).factorial : ℚ) * ((e' k).factorial : ℚ) * ((p ^ (tt k + 1)).factorial : ℚ) ^ (e' k))) =
        ∏ k, G.cUnit (p ^ (tt k + 1)) (e' k) * G.dUnit (p ^ (tt k + 1)) (e' k) (rh k) := by
      intro e'
      have hlet : ∀ k, (((rh k + p ^ (tt k + 1) * e' k).factorial : ℕ) : ℚ) =
          (((rh k).factorial : ℚ) * ((e' k).factorial : ℚ) * ((p ^ (tt k + 1)).factorial : ℚ) ^ (e' k)) *
            (G.cUnit (p ^ (tt k + 1)) (e' k) * G.dUnit (p ^ (tt k + 1)) (e' k) (rh k)) := by
        intro k
        rw [hA (tt k) (rh k) (e' k) (hrh k)]; ring
      rw [Finset.prod_congr rfl (fun k _ => hlet k), Finset.prod_mul_distrib]
      have hne : (∏ k, ((rh k).factorial : ℚ) * ((e' k).factorial : ℚ) *
          ((p ^ (tt k + 1)).factorial : ℚ) ^ (e' k)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
        have h1 : ((rh k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
        have h2 : ((e' k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
        have h3 : ((p ^ (tt k + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
        exact mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ h3)
      rw [mul_div_cancel_left₀ _ hne]
    have hk : ∀ (β : τ × Fin r → ℕ) (k : τ × Fin r),
        G.cUnit (p ^ (tt k + 1)) (ze β k) * G.dUnit (p ^ (tt k + 1)) (ze β k) (rh k) =
          G.cUnit (p ^ g k.1) (β k) * G.dUnit (p ^ g k.1) (β k) (ρ k.1 k.2) := by
      intro β k
      by_cases h0 : g k.1 = 0
      · have hr0 : ρ k.1 k.2 = 0 := by
          have h := hρ k.1 k.2
          rw [h0, pow_zero] at h
          omega
        have e1 : ze β k = 0 := by simp only [hze, if_pos h0]
        have e2 : rh k = 0 := hr0
        rw [e1, e2, unit_at_zero, h0, pow_zero, hr0, unit_level_one]
      · have e1 : ze β k = β k := by simp only [hze, if_neg h0]
        rw [e1, hlev k h0]
    have hprod : ∀ β : τ × Fin r → ℕ,
        (∏ k, G.cUnit (p ^ (tt k + 1)) (ze β k) * G.dUnit (p ^ (tt k + 1)) (ze β k) (rh k)) =
          ∏ t, PlaneGramData.gamDig (p ^ g t) (ρ t) (fun a => β (t, a)) := by
      intro β
      rw [Finset.prod_congr rfl (fun k _ => hk β k), Fintype.prod_prod_type]
      rfl
    have hsum : ∀ β : τ × Fin r → ℕ,
        (∑ j ∈ T, q j * ∏ k, ((ze β k).choose (j k) : ℚ)) =
          ∑ j ∈ T.filter (fun m => ∀ k : τ × Fin r, g k.1 = 0 → m k = 0), q j * ∏ k, ((β k).choose (j k) : ℚ) := by
      intro β
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hjz
      · congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases h0 : g k.1 = 0
        · simp only [hze, if_pos h0, hjz k h0, Nat.choose_zero_right]
        · simp only [hze, if_neg h0]
      · push Not at hjz
        obtain ⟨k, h0, hne⟩ := hjz
        rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
        simp only [hze, if_pos h0]
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne), Nat.cast_zero]
    refine ⟨T.filter (fun m => ∀ k : τ × Fin r, g k.1 = 0 → m k = 0), fun m => ((q m : ℚ) : G.KK O), ?_, ?_⟩
    · intro m hm
      have := hT m (Finset.mem_filter.mp hm).1
      exact ⟨vQ_rat_nonneg hp S _ this.2, by omega⟩
    · intro β
      have hb := hq (ze β)
      simp only [hquot, hprod, hsum] at hb
      have hv := vQ_rat_ge hp S _ c hb
      have e : ((∏ t, ((PlaneGramData.gamDig (p ^ g t) (ρ t) (fun a => β (t, a)) : ℚ) : G.KK O)) ^ ε -
          binomComb (T.filter (fun m => ∀ k : τ × Fin r, g k.1 = 0 → m k = 0))
            (fun m => ((q m : ℚ) : G.KK O)) β) =
          (((if decide (ε = -1) = true then (∏ t, PlaneGramData.gamDig (p ^ g t) (ρ t) (fun a => β (t, a)))⁻¹
            else ∏ t, PlaneGramData.gamDig (p ^ g t) (ρ t) (fun a => β (t, a))) -
            ∑ j ∈ T.filter (fun m => ∀ k : τ × Fin r, g k.1 = 0 → m k = 0),
              q j * ∏ k, ((β k).choose (j k) : ℚ) : ℚ) : G.KK O) := by
        unfold binomComb
        rcases hε with rfl | rfl
        · simp
        · simp
      rw [e]
      exact hv
end Formalism.MainNotions.PlaneGram
