-- Prove2me | solution 2 for Gp91.GlobalTheory.RatioMoment.ratio_moment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:01.14287+00:00
-- url     : https://prove2.me/submissions/a40c24e6-c0df-4775-92dc-aa463529bec3

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_be.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevEAddTwo
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGlModuleLevelSumNormSqLeStatement
import Definitions.hex_8c.hex_ef.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CayleyEndomorphismsModularStatement
import Definitions.hex_f2.hex_eb.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselCayleySideBoundStatement
import Definitions.hex_b0.hex_4a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupBesselGrowthStatement
import Definitions.hex_35.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuotientMeasureAeMemAndMeasurableBesselModelStatement
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_e6.hex_42.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupCayleyBound
import Theorems.hex_6b.hex_24.Thm_Gp91_GlobalTheory_RatioMoment_iterate_bound
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_af.hex_b6.Thm_GlobalTheory_T_unitaryGlModule_level_sum_norm_sq_le
import Theorems.hex_c2.hex_1a.Thm_GlobalTheory_lev_E_add_two
import Theorems.hex_d9.hex_fd.Thm_Gp91_GlobalTheory_T_bessel_cayley_side_bound
import Theorems.hex_9f.hex_03.Thm_Gp91_GlobalTheory_T_bessel_functional_l2_bound_and_isometry
import Theorems.hex_c9.hex_35.Thm_Gp91_GlobalTheory_T_cayley_endomorphisms_modular
import Theorems.hex_ea.hex_aa.Thm_Gp91_GlobalTheory_T_quotientMeasure_ae_mem_and_measurable_besselModel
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.RatioMoment
namespace Gp91.GlobalTheory.RatioMoment
theorem _root_.solution : HypsG → ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (lam : Fin (2 * r + k + 1) → ℝ) (u : ℕ → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)) (R : (Fin (2 * r + k + 1) → ℤ) → Rep k r) (l : ∀ ν, (R ν).H → Wp) (dg : (Fin (2 * r + k + 1) → ℤ) → ℝ) (Q : Mx k r) (E : ∀ ν, Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ (R ν).smSub), SetupG lam u b bv ga h q0 z π μW μN μG νq R l dg → PI.UpqRep.IsCayleyU k r (PI.BesselPeriodGGP.eps48 k r) Q → (∀ ν, n1 ν ≤ q0 → (R ν).IsE Q (E ν) ∧ Formalism.REAL.GlRel (E ν)) → ∀ ν, n1 ν ≤ q0 → ∀ (j q : ℕ), j + 2 * q ≤ 4 * (2 * r + k + 1) ^ 2 → ∀ (a : Fin r) (w : (R ν).smSub), Lev (PI.BesselPeriodGGP.eps48 k r) (E ν) (fun a => lam a + ((ν : Fin (2 * r + k + 1) → ℤ) a : ℝ)) j w → ∫⁻ x, ENNReal.ofReal ((lenA k r z (Matrix.of x) a.succ / lenA k r z (Matrix.of x) a.castSucc) ^ (2 * q) * (dg ν * ‖l ν ((R ν).σ (Matrix.of x) w)‖ ^ 2)) ∂νq ≤ ENNReal.ofReal ((b ^ 2) ^ (2 * q) * ‖w‖ ^ 2) := by
  intro hH k r Wp _ _ _ _ lam u b bv ga h q0 z π μW μN μG νq R l dg Q E hS hQ hE ν hn j q hjq a w hw
  have h0all := (Gp91.GlobalTheory.T.bessel_functional_l2_bound_and_isometry hH k r Wp lam u b bv ga h q0 z π μW μN μG νq R l dg hS ν hn).1
  obtain ⟨hnum, hfam, hside, hsf⟩ := hS
  have hk : 1 ≤ k := hnum.1
  have hDG := hfam ν hn
  obtain ⟨hE1, hGl⟩ := hE ν hn
  have hMod := Gp91.GlobalTheory.T.cayley_endomorphisms_modular hH k r _ _ (R ν) hk hDG Q (E ν) hQ hE1
  obtain ⟨hBeL, hdg, -⟩ := hsf ν hn
  have hKF : PI.KFinSmooth := hH.1.2.2.1
  obtain ⟨hae, -, hlen, hmeas⟩ :=
    Gp91.GlobalTheory.T.quotientMeasure_ae_mem_and_measurable_besselModel hKF k r _ _ (R ν) Wp z π u μW μN μG νq hDG hside
  have hν : ∀ i, |((ν i : ℤ) : ℝ)| ≤ q0 := by
    intro i
    have h1 : (ν i).natAbs ≤ n1 ν :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ((ν i).natAbs : ℝ) ≤ q0 := by exact_mod_cast h1.trans hn
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  obtain ⟨-, -, -, -, -, hlo, hhi, hbd, -, hga, hgap, -, hq0ga, hq0h, hbv⟩ := hnum
  have i0 : k - 1 < 2 * r + k + 1 := by omega
  have i1 : k < 2 * r + k + 1 := by omega
  have hbvq : 100 * ((q0 : ℝ) + 1) ≤ bv := by
    have e1 : k - (k - 1) = 1 := by omega
    have e2 : ¬ k < k - 1 := by omega
    have hne : PI.BesselPeriodGGP.eps48 k r ⟨k - 1, i0⟩ ≠ PI.BesselPeriodGGP.eps48 k r ⟨k, i1⟩ := by
      simp [PI.BesselPeriodGGP.eps48, e1, e2]
    have g1 := hgap _ _ hne
    have a1 := hhi ⟨k - 1, i0⟩ (show k ≤ k - 1 + 1 by omega)
    have a2 := hhi ⟨k, i1⟩ (show k ≤ k + 1 by omega)
    have : |lam ⟨k - 1, i0⟩ - lam ⟨k, i1⟩| ≤ bv := by
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have hq0h' : 100 * ((q0 : ℝ) + 1) ≤ h := by exact_mod_cast hq0h
    linarith
  have hbvb : bv ≤ b := by
    have a1 := hhi ⟨k - 1, i0⟩ (show k ≤ k - 1 + 1 by omega)
    have := hbd ⟨k - 1, i0⟩
    rw [abs_le] at this
    linarith [a1.2]
  have hShape : BranchingSupport.Shape (PI.BesselPeriodGGP.eps48 k r) k
      (fun i => lam i + ((ν i : ℤ) : ℝ)) bv := by
    obtain ⟨h', hgap', hgok'⟩ := hDG.gap
    have hmuA := hDG.hc.1
    have hh' : 2 ≤ h' := by
      have := hgok'.2.1
      have : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * r + k + 1))
      nlinarith
    have hq0 : ((q0 : ℝ)) ≤ bv / 100 := by linarith
    refine ⟨hk, by omega, ?_, ?_, ?_, hbv⟩
    · intro x c hxc
      have hpos : ∀ y y' : Fin (2 * r + k + 1), y < y' →
          0 < (lam y + ((ν y : ℤ) : ℝ)) - (lam y' + ((ν y' : ℤ) : ℝ)) :=
        fun y y' hyy => sub_pos.2 (hmuA hyy)
      have hdiff : ∀ y y' : Fin (2 * r + k + 1), y < y' →
          PI.BesselPeriodGGP.eps48 k r y ≠ PI.BesselPeriodGGP.eps48 k r y' →
          2 ≤ (lam y + ((ν y : ℤ) : ℝ)) - (lam y' + ((ν y' : ℤ) : ℝ)) := by
        intro y y' hyy hne
        have g := hgap' y y' hne
        rw [abs_of_pos (hpos y y' hyy)] at g
        linarith
      by_cases hε : PI.BesselPeriodGGP.eps48 k r x = PI.BesselPeriodGGP.eps48 k r c
      · have hxc' : (x : ℕ) < c := hxc
        have nx := hν x
        have nc := hν c
        rw [abs_le] at nx nc
        by_cases hc : (c : ℕ) + 1 < k
        · have := hga x c hxc hc
          have hq0ga' : 100 * ((q0 : ℝ) + 1) ≤ ga := by exact_mod_cast hq0ga
          linarith
        · by_cases hc' : (c : ℕ) = k - 1
          · have l1 := hlo x (by omega)
            have l2 := hhi c (by omega)
            linarith [l1.1, l2.2]
          · have hb' : (c : ℕ) - 1 < 2 * r + k + 1 := by omega
            let y : Fin (2 * r + k + 1) := ⟨c - 1, hb'⟩
            have hyc : y < c := by show (c : ℕ) - 1 < c; omega
            have hεy : PI.BesselPeriodGGP.eps48 k r y ≠ PI.BesselPeriodGGP.eps48 k r c := by
              have n1' : ¬ ((c : ℕ) - 1 < k - 1) := by omega
              have n2' : ¬ ((c : ℕ) < k - 1) := by omega
              simp only [PI.BesselPeriodGGP.eps48, y, n1', n2', if_false]
              rcases Nat.mod_two_eq_zero_or_one ((c : ℕ) - (k - 1)) with h0 | h1
              · have : ((c : ℕ) - 1 - (k - 1)) % 2 = 1 := by omega
                simp [h0, this]
              · have : ((c : ℕ) - 1 - (k - 1)) % 2 = 0 := by omega
                simp [h1, this]
            have hxy : x < y := by
              have hle : (x : ℕ) ≤ (c : ℕ) - 1 := by omega
              rcases Nat.lt_or_ge (x : ℕ) ((c : ℕ) - 1) with hlt | hge
              · exact hlt
              · exfalso
                have hxeq : x = y := Fin.ext (by show (x : ℕ) = (c : ℕ) - 1; omega)
                exact hεy (hxeq ▸ hε)
            have d1 := hpos x y hxy
            have d2 := hdiff y c hyc hεy
            linarith
      · exact hdiff x c hxc hε
    · intro x hx
      have hx' : (x : ℕ) < k - 1 := by omega
      refine ⟨by simp [PI.BesselPeriodGGP.eps48, hx'], ?_, ?_⟩ <;>
      · have l1 := hlo x hx
        have nx := hν x
        rw [abs_le] at nx
        linarith [l1.1, l1.2]
    · intro x hx
      have l1 := hhi x hx
      have nx := hν x
      rw [abs_le] at nx
      constructor <;> linarith [l1.1, l1.2]
  refine iterate_bound νq
    (fun x => lenA k r z (Matrix.of x) a.succ / lenA k r z (Matrix.of x) a.castSucc)
    (fun (w : ↥(R ν).smSub) x => dg ν * ‖l ν ((R ν).σ (Matrix.of x) w)‖ ^ 2)
    (fun c e w => E ν c e w)
    (fun j w => Lev (PI.BesselPeriodGGP.eps48 k r) (E ν) (fun i => lam i + ((ν i : ℤ) : ℝ)) j w)
    (4 * (2 * r + k + 1) ^ 2) (b ^ 2) (sq_nonneg b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ q j hjq w hw
  · exact (hlen a.succ).div (hlen a.castSucc)
  · intro v
    exact (((hmeas (l ν) hBeL.1 v v.2).norm).aemeasurable.pow_const 2).const_mul (dg ν)
  · intro v x
    exact mul_nonneg hdg.le (sq_nonneg _)
  · filter_upwards [hae] with x hx
    intro v
    have h1 := Gp91.GlobalTheory.T.bessel_cayley_side_bound hKF k r _ _ (R ν) Wp z π u μW μN μG νq (l ν) Q (E ν) hDG hside
      hBeL.1 hQ hE1 (Matrix.of x) hx a v
    have h2 := mul_le_mul_of_nonneg_left h1 hdg.le
    simp only [Finset.mul_sum] at h2
    beta_reduce
    calc _ = dg ν * ((lenA k r z (Matrix.of x) a.succ / lenA k r z (Matrix.of x) a.castSucc) ^ 2 *
          ‖l ν ((R ν).σ (Matrix.of x) v)‖ ^ 2) := by ring
      _ ≤ _ := h2
  · intro j' v hv c e
    exact _root_.GlobalTheory.lev_E_add_two _ _ _ _ _ j' v hGl hMod.2.1 hv c e
  · intro j' v hj' hv
    have := _root_.GlobalTheory.T.unitaryGlModule_level_sum_norm_sq_le _ _ _ _ _ k j' bv b v hMod hShape hbvb hj' hv
    calc _ ≤ b ^ 4 * ‖v‖ ^ 2 := this
      _ = (b ^ 2) ^ 2 * ‖v‖ ^ 2 := by ring
  · intro v
    exact h0all v v.2
end Gp91.GlobalTheory.RatioMoment
