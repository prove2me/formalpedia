-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.vermaCoord_canon_mul_e_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:14.781217+00:00
-- url     : https://prove2.me/submissions/fb8c59cc-a8a2-4e13-8a76-ecff1bab6aa2

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Theorems.hex_4a.hex_3e.Thm_GroundTheory_Automorphic_HarishChandra_vermaCoord_canon_of_not
import Theorems.hex_29.hex_22.Thm_GroundTheory_Automorphic_HarishChandra_vermaCoord_eq_zero_of_mem_nPlusU
import Theorems.hex_8b.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_canon_mul_e_diag_of_not_hasUpper
import Theorems.hex_58.hex_13.Thm_GroundTheory_Automorphic_HarishChandra_canon_mem_nPlusU
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_b3.hex_29.Thm_GroundTheory_Automorphic_HarishChandra_not_lower_of_diag
import Theorems.hex_b5.hex_7f.Thm_GroundTheory_Automorphic_HarishChandra_not_upper_of_diag
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution (lam : Fin n → ℂ) (m : Fin n × Fin n →₀ ℕ) (k : Fin n) :
    vermaCoord lam (canon m * (e (k, k) - algebraMap ℂ (U n) (lam k))) = 0 := by
  by_cases h : HasUpper m
  · refine vermaCoord_eq_zero_of_mem_nPlusU lam ?_
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.sub_mem _ (mul_e_diag_mem_nPlusU (canon_mem_nPlusU h) k)
      (Submodule.smul_mem _ _ (canon_mem_nPlusU h))
  · have hnu : ¬ HasUpper (m + Finsupp.single (k, k) 1) := by
      rintro ⟨a, ha, hne⟩
      apply h
      refine ⟨a, ha, ?_⟩
      have hak : a ≠ (k, k) := fun hak => not_upper_of_diag (a := (k, k)) rfl (hak ▸ ha)
      simpa [Finsupp.single_apply, Ne.symm hak] using hne
    have hlow : lowPart (m + Finsupp.single (k, k) 1) = lowPart m := by
      ext a
      simp only [lowPart, Finsupp.filter_apply, Finsupp.add_apply]
      split_ifs with ha
      · have hak : a ≠ (k, k) := fun hak => not_lower_of_diag (a := (k, k)) rfl (hak ▸ ha)
        simp [Finsupp.single_apply, Ne.symm hak]
      · rfl
    have hdiag : diagExp (m + Finsupp.single (k, k) 1) = diagExp m + Finsupp.single k 1 := by
      ext i
      simp only [diagExp_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, and_self]
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, map_sub, map_smul,
      canon_mul_e_diag_of_not_hasUpper h, vermaCoord_canon_of_not lam hnu,
      vermaCoord_canon_of_not lam h, hlow, hdiag, Finsupp.smul_single,
      show monomial (diagExp m + Finsupp.single k 1) (1 : ℂ) = monomial (diagExp m) 1 * X k by
        rw [X, monomial_mul, mul_one],
      eval_mul, eval_X, smul_eq_mul, mul_comm (lam k), sub_self]
end GroundTheory.Automorphic.HarishChandra
