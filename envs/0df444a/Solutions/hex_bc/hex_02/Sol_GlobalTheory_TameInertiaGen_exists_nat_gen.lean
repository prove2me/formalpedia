-- Prove2me | solution 1 for GlobalTheory.TameInertiaGen.exists_nat_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:06:25.32999+00:00
-- url     : https://prove2.me/submissions/2987dc02-9007-4122-8d05-3a847c3f30a8

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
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
theorem _root_.solution {Ω : Type*} [Field Ω] [CharZero Ω] (A : ValuationSubring Ω) :
    ∃ p : ℕ, p ≠ 0 ∧ ∀ a : ℕ, a ≠ 0 → ∃ k : ℕ, A.valuation (a : Ω) = A.valuation (p : Ω) ^ k := by
  have hle : ∀ z : ℤ, A.valuation (z : Ω) ≤ 1 := fun z =>
    (A.valuation_le_one_iff _).mpr (intCast_mem A z)
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ, p ≠ 0 ∧ ∀ q : ℕ, q.Prime → q = p ∨ A.valuation (q : Ω) = 1 := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ A.valuation (p : Ω) < 1
    · obtain ⟨p, hp, hv⟩ := h
      refine ⟨p, hp.ne_zero, fun q hq => ?_⟩
      by_contra hc
      rw [not_or] at hc
      have hq1 : A.valuation (q : Ω) < 1 := lt_of_le_of_ne (by simpa using hle q) hc.2
      obtain ⟨x, y, hxy⟩ : IsCoprime (q : ℤ) (p : ℤ) :=
        Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hp).2 hc.1)
      have e : (x : Ω) * q + (y : Ω) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hxy
      have : A.valuation ((x : Ω) * q + (y : Ω) * p) < 1 := by
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hle x) zero_le hq1
        · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hle y) zero_le hv
      rw [e, map_one] at this
      exact lt_irrefl _ this
    · refine ⟨1, one_ne_zero, fun q hq => Or.inr ?_⟩
      exact le_antisymm (by simpa using hle q) (not_lt.1 fun h' => h ⟨q, hq, h'⟩)
  refine ⟨p, hp0, fun a => ?_⟩
  induction a using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _; exact ⟨0, by simp⟩
  | prime q hq =>
    intro _
    rcases hp q hq with rfl | h
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  | mul a b ha hb =>
    intro h
    obtain ⟨k, hk⟩ := ha (left_ne_zero_of_mul h)
    obtain ⟨l, hl⟩ := hb (right_ne_zero_of_mul h)
    exact ⟨k + l, by rw [Nat.cast_mul, map_mul, hk, hl, pow_add]⟩
end GlobalTheory.TameInertiaGen
