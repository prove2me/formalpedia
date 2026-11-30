-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.flt_g_pascal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:16:27.084479+00:00
-- url     : https://prove2.me/submissions/61cac7c7-6567-4168-a55b-8dada8f5cfa0

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Classical
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (R : Type*) [CommRing R] {σ : Type*} (m be : σ →₀ ℕ) (a : σ) :
    flt_g R (m + Finsupp.single a 1) be =
      flt_g R m be * X a + (if a ∈ be.support then flt_g R m (be - Finsupp.single a 1) else 0) := by
  classical
  simp only [flt_g]
  have hX : ∀ (s : σ →₀ ℕ) (c : R), monomial s c * X a = monomial (s + Finsupp.single a 1) c := fun s c => by
    rw [← pow_one (X a), MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
  rw [hX]
  by_cases h : a ∈ be.support
  · rw [if_pos h]
    have hba : be a ≠ 0 := Finsupp.mem_support_iff.1 h
    obtain ⟨b, hb⟩ : ∃ b, be a = b + 1 := ⟨be a - 1, by omega⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ k ∈ be.support.erase a, (m k).choose (be k) := ⟨_, rfl⟩
    have hP0 : (be.prod fun k j => ((m + Finsupp.single a 1 : σ →₀ ℕ) k).choose j) = (m a + 1).choose (be a) * Q := by
      rw [hQ]
      simp only [Finsupp.prod]
      rw [← Finset.mul_prod_erase _ _ h]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun k hk => by
          have hka : a ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
          simp [Finsupp.single_apply, hka]
    have hP1 : (be.prod fun k j => (m k).choose j) = (m a).choose (be a) * Q := by
      rw [hQ]
      simp only [Finsupp.prod]
      rw [← Finset.mul_prod_erase _ _ h]
    have hsub : (be - Finsupp.single a 1).support ⊆ be.support := fun k hk =>
      Finsupp.mem_support_iff.2 fun h0 => (Finsupp.mem_support_iff.1 hk) (by simp [h0])
    have hP2 : ((be - Finsupp.single a 1).prod fun k j => (m k).choose j) = (m a).choose (be a - 1) * Q := by
      rw [hQ, Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => Nat.choose_zero_right _),
        ← Finset.mul_prod_erase _ _ h]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun k hk => by
          have hka : a ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
          simp [Finsupp.single_apply, hka]
    have hle : Q ≠ 0 → ∀ k, k ≠ a → be k ≤ m k := by
      intro hQ0 k hk
      rw [hQ] at hQ0
      by_cases hks : k ∈ be.support
      · have h1 := (Finset.prod_ne_zero_iff.1 hQ0) k (Finset.mem_erase.2 ⟨hk, hks⟩)
        by_contra hlt
        push_neg at hlt
        exact h1 (Nat.choose_eq_zero_of_lt hlt)
      · have h0 : be k = 0 := by
          by_contra h0
          exact hks (Finsupp.mem_support_iff.2 h0)
        omega
    rw [hP0, hP1, hP2, hb, Nat.choose_succ_succ, Nat.add_sub_cancel]
    by_cases h1 : (m a).choose (b + 1) * Q = 0
    · rw [h1, Nat.cast_zero, MvPolynomial.monomial_zero, zero_add]
      by_cases h2 : (m a).choose b * Q = 0
      · rw [add_mul, h1, h2]
        simp
      · have hx : m + Finsupp.single a 1 - be = m - (be - Finsupp.single a 1) := Finsupp.ext fun k => by
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
          split_ifs with hka
          · subst hka
            omega
          · omega
        have hc : ((m a).choose b + (m a).choose (b + 1)) * Q = (m a).choose b * Q := by
          rw [add_mul, h1, add_zero]
        rw [hx, hc]
    · have hQ0 : Q ≠ 0 := right_ne_zero_of_mul h1
      have hab : b + 1 ≤ m a := by
        by_contra hlt
        push_neg at hlt
        exact h1 (by rw [Nat.choose_eq_zero_of_lt hlt, zero_mul])
      have hx1 : m + Finsupp.single a 1 - be = m - be + Finsupp.single a 1 := Finsupp.ext fun k => by
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
        split_ifs with hka
        · subst hka
          omega
        · have h3 := hle hQ0 k (Ne.symm hka)
          omega
      have hx2 : m - (be - Finsupp.single a 1) = m - be + Finsupp.single a 1 := Finsupp.ext fun k => by
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
        split_ifs with hka
        · subst hka
          omega
        · have h3 := hle hQ0 k (Ne.symm hka)
          omega
      rw [hx1, hx2, ← _root_.map_add (monomial (m - be + Finsupp.single a 1)), ← Nat.cast_add]
      congr 2
      ring
  · rw [if_neg h, add_zero]
    have hba : be a = 0 := by
      by_contra h0
      exact h (Finsupp.mem_support_iff.2 h0)
    have hx : m + Finsupp.single a 1 - be = m - be + Finsupp.single a 1 := Finsupp.ext fun k => by
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hka
      · subst hka
        omega
      · omega
    have hp : (be.prod fun k j => ((m + Finsupp.single a 1 : σ →₀ ℕ) k).choose j) = be.prod fun k j => (m k).choose j := by
      simp only [Finsupp.prod]
      exact Finset.prod_congr rfl fun k hk => by
        have hka : a ≠ k := fun h' => h (by rw [h']; exact hk)
        simp [Finsupp.single_apply, hka]
    rw [hx, hp]
end Formalism.MainNotions.G.GLWeightTheory
