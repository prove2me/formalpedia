-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.eval_eq_eval_reflect_of_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:03:25.036554+00:00
-- url     : https://prove2.me/submissions/ea59f02e-28f6-4793-a38e-ad7b8ae12fba

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Theorems.hex_e4.hex_cd.Thm_GroundTheory_Automorphic_HarishChandra_nPlusU_le_vermaIdeal
import Theorems.hex_45.hex_a3.Thm_GroundTheory_Automorphic_HarishChandra_mul_mem_vermaIdeal
import Theorems.hex_d0.hex_6a.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_sub_eval_mem_vermaIdeal
import Theorems.hex_51.hex_79.Thm_GroundTheory_Automorphic_HarishChandra_vermaCoord_vermaIdeal
import Theorems.hex_6e.hex_c6.Thm_GroundTheory_Automorphic_HarishChandra_vermaCoord_e_pow
import Theorems.hex_25.hex_e1.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_mul_e_pow
import Theorems.hex_2f.hex_bb.Thm_GroundTheory_Automorphic_HarishChandra_mul_pow_mem_vermaIdeal
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_82.hex_10.Thm_GroundTheory_Automorphic_HarishChandra_eval_translate
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_a7.hex_2c.Thm_GroundTheory_Automorphic_HarishChandra_mem_centralizerT_of_mem_center
import Theorems.hex_08.hex_16.Thm_GroundTheory_Automorphic_HarishChandra_mul_mem_nPlusU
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
variable {i j : Fin n}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution (hij : (j : ℕ) = i + 1) {z : U n}
    (hz : z ∈ Subalgebra.center ℂ (U n)) (lam : Fin n → ℂ) (m : ℕ) (hm : lam i - lam j = m) :
    eval lam (hcProjLin z) =
      eval (lam + fun k => ((m : ℂ) + 1) * rootAt (j, i) k) (hcProjLin z) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  set p := hcProjLin z
  set Y := e (n := n) (j, i) ^ (m + 1)
  have hN : z - hcEmb p ∈ nPlusU n :=
    sub_hcEmb_mem_nPlusU (commute_e_diag_of_mem (mem_centralizerT_of_mem_center hz))
  set c : Fin n → ℂ := fun k => ((m + 1 : ℕ) : ℂ) * rootAt (j, i) k with hc_def
  have hc : c = fun k => ((m : ℂ) + 1) * rootAt (j, i) k := by
    ext k; simp [c]
  have hA : Y * z - eval lam p • Y ∈ vermaIdeal lam := by
    have : Y * z - eval lam p • Y =
        Y * (z - hcEmb p) + Y * (hcEmb p - algebraMap ℂ (U n) (eval lam p)) := by
      rw [mul_sub, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]; abel
    rw [this]
    exact Submodule.add_mem _ (nPlusU_le_vermaIdeal lam (mul_mem_nPlusU _ hN))
      (mul_mem_vermaIdeal lam _ (hcEmb_sub_eval_mem_vermaIdeal lam p))
  have hB : z * Y - eval (lam + c) p • Y ∈ vermaIdeal lam := by
    have h1 : hcEmb p * Y = Y * hcEmb (translate c p) := hcEmb_mul_e_pow (j, i) (m + 1) p
    have : z * Y - eval (lam + c) p • Y = (z - hcEmb p) * Y +
        Y * (hcEmb (translate c p) - algebraMap ℂ (U n) (eval lam (translate c p))) := by
      rw [eval_translate, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, ← h1, sub_mul]; abel
    rw [this]
    exact Submodule.add_mem _ (mul_pow_mem_vermaIdeal hij lam m hm hN)
      (mul_mem_vermaIdeal lam _ (hcEmb_sub_eval_mem_vermaIdeal lam _))
  have hcomm : Y * z = z * Y := (Subalgebra.mem_center_iff.1 hz Y)
  have hdiff : (eval (lam + c) p - eval lam p) • Y ∈ vermaIdeal lam := by
    have := Submodule.sub_mem _ hA hB
    rw [hcomm, sub_sub_sub_cancel_left, ← sub_smul] at this
    exact this
  have hlow : IsLower (j, i) := by
    simp only [IsLower]; rw [Fin.lt_def, hij]; omega
  have h0 := vermaCoord_vermaIdeal lam hdiff
  rw [map_smul, vermaCoord_e_pow lam hlow, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero, sub_eq_zero] at h0
  rw [← hc]
  exact h0.symm
end GroundTheory.Automorphic.HarishChandra
