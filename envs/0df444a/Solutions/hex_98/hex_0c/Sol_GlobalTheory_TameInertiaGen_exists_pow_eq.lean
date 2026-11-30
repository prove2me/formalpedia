-- Prove2me | solution 1 for GlobalTheory.TameInertiaGen.exists_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:15:19.152101+00:00
-- url     : https://prove2.me/submissions/2d476ca0-c973-424c-984b-721ec883538a

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
namespace GlobalTheory.TameInertiaGen
theorem _root_.solution {Ω : Type*} [Field Ω] [CharZero Ω] (A : ValuationSubring Ω) {p : ℕ} (hp0 : p ≠ 0)
    (hp : ∀ a : ℕ, a ≠ 0 → ∃ k : ℕ, A.valuation (a : Ω) = A.valuation (p : Ω) ^ k)
    {y : Ω} (hy0 : y ≠ 0) (hy : IsAlgebraic ℤ y) :
    ∃ (m : ℕ) (k : ℤ), m ≠ 0 ∧ A.valuation y ^ m = A.valuation (p : Ω) ^ k := by
  obtain ⟨f, hf0, hf⟩ := hy
  have hz : ∀ a : ℤ, a ≠ 0 → ∃ k : ℕ, A.valuation (a : Ω) = A.valuation (p : Ω) ^ k := by
    intro a ha
    obtain ⟨k, hk⟩ := hp a.natAbs (Int.natAbs_ne_zero.2 ha)
    refine ⟨k, ?_⟩
    rw [← hk]
    rcases Int.natAbs_eq a with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  have hvy : A.valuation y ≠ 0 := by simpa using hy0
  have hvp : A.valuation (p : Ω) ≠ 0 := by simpa using hp0
  let t : ℕ → Ω := fun i => (f.coeff i : Ω) * y ^ i
  have hsum : ∑ i ∈ f.support, t i = 0 := by
    rw [← hf, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    simp [t]
  obtain ⟨i, hi, hmax⟩ := f.support.exists_max_image (fun i => A.valuation (t i))
    (Polynomial.support_nonempty.2 hf0)
  have hti : ∀ i ∈ f.support, A.valuation (t i) ≠ 0 := by
    intro i hi
    have := Polynomial.mem_support_iff.1 hi
    simp [t, this, hy0]
  obtain ⟨j, hj, hji, he⟩ : ∃ j ∈ f.support, j ≠ i ∧ A.valuation (t j) = A.valuation (t i) := by
    by_contra hc
    push Not at hc
    have h1 : A.valuation (∑ j ∈ f.support.erase i, t j) < A.valuation (t i) :=
      Valuation.map_sum_lt _ (hti i hi) fun j hj =>
        lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
          (hc j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    rw [← Finset.add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg] at hsum
    rw [hsum, Valuation.map_neg] at h1
    exact lt_irrefl _ h1
  have main : ∀ i ∈ f.support, ∀ j ∈ f.support, i < j → A.valuation (t j) = A.valuation (t i) →
      ∃ (m : ℕ) (k : ℤ), m ≠ 0 ∧ A.valuation y ^ m = A.valuation (p : Ω) ^ k := by
    intro i hi j hj hij he
    obtain ⟨a, ha⟩ := hz _ (Polynomial.mem_support_iff.1 hi)
    obtain ⟨b, hb⟩ := hz _ (Polynomial.mem_support_iff.1 hj)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨m + 1, (a : ℤ) - b, by omega, ?_⟩
    simp only [t, map_mul, map_pow, ha, hb] at he
    rw [zpow_sub₀ hvp, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hvp)]
    apply mul_right_cancel₀ (pow_ne_zero i hvy)
    rw [← he, add_assoc, pow_add (A.valuation y) i]
    ac_rfl
  rcases lt_or_gt_of_ne hji with h | h
  · exact main j hj i hi h he.symm
  · exact main i hi j hj h he
end GlobalTheory.TameInertiaGen
