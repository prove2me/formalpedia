-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.numeric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:16:26.98524+00:00
-- url     : https://prove2.me/submissions/75d3a9c4-30bf-47aa-8a6c-327a8d2dea49

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_FiltrationEquivalenceRelation_sb_of_not
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
import Theorems.hex_55.hex_e7.Thm_GlobalTheory_FiltrationEquivalenceRelation_sum_diff
import Theorems.hex_2a.hex_13.Thm_GlobalTheory_FiltrationEquivalenceRelation_casK_eq
import Theorems.hex_a0.hex_2a.Thm_GlobalTheory_FiltrationEquivalenceRelation_blattner_eq
import Theorems.hex_66.hex_46.Thm_GlobalTheory_FiltrationEquivalenceRelation_rhoSq_le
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
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution {lam : Ix p q → ℚ} (hl : IsParam lam)
    (g1 : GapGt lam (((p + q : ℕ) : ℝ) ^ 3 / 24 + 1)) (g2 : GapGt lam (((p + q : ℕ) : ℝ) - 1))
    {ν : Ix p q → ℝ} {c d : Ix p q} (hcd : ¬ sameBlock c d)
    (hν : ∀ a, ν a = ((blattner lam a : ℚ) : ℝ) - (if a = c then 1 else 0) + (if a = d then 1 else 0))
    (hc : ((normSq lam - rhoSq (p + q) : ℚ) : ℝ) ≤
      casK ν - ∑ a, ∑ b, if ¬ sameBlock a b ∧ lam b < lam a then ν a - ν b else 0) :
    casK (fun a => ((blattner lam a : ℚ) : ℝ)) + ((p + q : ℕ) : ℝ) + 2 ≤ casK ν := by
  have hne : c ≠ d := fun h => hcd (h ▸ sb_refl c)
  set L : Ix p q → ℝ := fun a => ((blattner lam a : ℚ) : ℝ) with hL
  have s1 : ∀ f : Ix p q → ℝ, ∑ a, ν a * f a = ∑ a, L a * f a - f c + f d := by
    intro f
    simp only [hν, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hL]
  have s2 : ∑ a, ν a ^ 2 = ∑ a, L a ^ 2 - 2 * L c + 2 * L d + 2 := by
    have t1 := s1 ν
    have t2 := s1 L
    have t3 := hν c
    have t4 := hν d
    simp only [hne, hne.symm, if_true, if_false] at t3 t4
    simp only [sq]
    have t5 : ∑ a, L a * ν a = ∑ a, ν a * L a := Finset.sum_congr rfl fun a _ => mul_comm _ _
    simp only [hL] at *
    linarith
  have bc := blattner_eq hl c
  have bd := blattner_eq hl d
  rcases lt_or_gt_of_ne (hl.1.ne hne) with hlt | hlt
  · obtain ⟨k, hk⟩ := hl.2.2.2 d c
    have g := g2 d c (fun h => hcd (sb_symm h))
    rw [hk] at g
    have hk0 : (0 : ℚ) < k := by rw [← hk]; linarith
    have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [Rat.cast_intCast, abs_of_pos hk1] at g
    have hk2 : ((p + q : ℕ) : ℤ) - 1 < k := by exact_mod_cast g
    have hk3 : ((p + q : ℕ) : ℝ) ≤ k := by
      have : ((p + q : ℕ) : ℤ) ≤ k := by omega
      exact_mod_cast this
    have hk4 : (lam d : ℝ) - lam c = k := by exact_mod_cast hk
    have n1 : rN lam c ≤ ∑ a, if sameBlock a d then (1 : ℝ) else 0 := by
      have u1 : (0 : ℝ) ≤ ∑ b, if ¬ sameBlock b c ∧ lam c < lam b then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
      have u2 : (∑ b, if ¬ sameBlock c b ∧ lam b < lam c then (1 : ℝ) else 0) ≤
          ∑ a, if sameBlock a d then (1 : ℝ) else 0 := Finset.sum_le_sum fun b _ => by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (sb_of_not (fun h => h1.1 (sb_symm h)) hcd) h2
        all_goals norm_num
      unfold rN; linarith
    have n2 : -(∑ a, if sameBlock c a then (1 : ℝ) else 0) ≤ rN lam d := by
      have u1 : (0 : ℝ) ≤ ∑ b, if ¬ sameBlock d b ∧ lam b < lam d then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
      have u2 : (∑ b, if ¬ sameBlock b d ∧ lam d < lam b then (1 : ℝ) else 0) ≤
          ∑ a, if sameBlock c a then (1 : ℝ) else 0 := Finset.sum_le_sum fun b _ => by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (sb_of_not hcd (fun h => h1.1 (sb_symm h))) h2
        all_goals norm_num
      unfold rN; linarith
    have n3 := blk hcd
    rw [casK_eq, casK_eq, s1, s2]
    simp only [hL] at *
    linarith
  · exfalso
    have g := g1 c d hcd
    have hk1 : (0 : ℝ) < (lam c : ℝ) - lam d := by
      have : (lam d : ℝ) < lam c := by exact_mod_cast hlt
      linarith
    rw [Rat.cast_sub, abs_of_pos hk1] at g
    rw [sum_diff, casK_eq, s1, s2] at hc
    have s3 := s1 (rN lam)
    have s4 : ∑ a, L a ^ 2 + ∑ a, L a * rC a - ∑ a, L a * rN lam a ≤ ∑ a, (lam a : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [hL]
      rw [blattner_eq hl]
      nlinarith [sq_nonneg (rN lam a - rC a)]
    have s5 := rhoSq_le (p + q)
    have s6 : ((normSq lam - rhoSq (p + q) : ℚ) : ℝ) = ∑ a, (lam a : ℝ) ^ 2 - ((rhoSq (p + q) : ℚ) : ℝ) := by
      simp [normSq]
    rw [s6] at hc
    change _ ≤ _ - ∑ a, ν a * rN lam a at hc
    simp only [hL] at *
    linarith
end GlobalTheory.FiltrationEquivalenceRelation
