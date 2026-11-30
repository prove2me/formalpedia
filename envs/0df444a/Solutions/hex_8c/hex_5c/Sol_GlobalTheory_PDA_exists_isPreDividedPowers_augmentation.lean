-- Prove2me | solution 1 for GlobalTheory.PDA.exists_isPreDividedPowers_augmentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:55.392315+00:00
-- url     : https://prove2.me/submissions/fdf84506-5094-4bec-b6fe-be4c91c89c32

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_59.hex_4b.Thm_GlobalTheory_PDA_PDPoly_coeff_expTerm
import Theorems.hex_a3.hex_c8.Thm_GlobalTheory_PDA_PDPoly_isExpSer_augExp
import Theorems.hex_25.hex_6a.Thm_GlobalTheory_PDA_PDPoly_augExp_add
import Theorems.hex_56.hex_d1.Thm_GlobalTheory_PDA_PDPoly_mem_aug_iff
import Theorems.hex_96.hex_0f.Thm_GlobalTheory_PDA_PDPoly_coeff_one_prod
import Theorems.hex_b4.hex_81.Thm_GlobalTheory_PDA_PDPoly_augExp_e
import Theorems.hex_12.hex_cd.Thm_GlobalTheory_PDA_PDPoly_coeff_prod_mem_aug
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_PDA_PDPoly_coeff_augExp_mul
import Theorems.hex_d4.hex_b2.Thm_GlobalTheory_PDA_PDPoly_augDP_of_mem
import Theorems.hex_92.hex_14.Thm_GlobalTheory_PDA_PDPoly_e_succ_mem_aug
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
theorem _root_.solution : ∀ (B : Type) [CommRing B] (Q : PDPoly B), ∃ η : ℕ → Q.P → Q.P, IsPreDP Q.aug η ∧
    ∀ n k : ℕ, η n (Q.e (k + 1)) = (n.uniformBell (k + 1) : Q.P) * Q.e (n * (k + 1)) := by
  intro B _ Q
  refine ⟨Q.augDP, ⟨fun n x hx ↦ by simp [PDPoly.augDP, hx], fun x hx ↦ ?_, fun x hx ↦ ?_, fun n hn x hx ↦ ?_,
    fun n x hx y hy ↦ ?_, fun n a x hx ↦ ?_, fun m n x hx ↦ ?_⟩, fun n k ↦ ?_⟩
  · rw [Q.augDP_of_mem hx]; exact (Q.isExpSer_augExp x).1
  · rw [Q.augDP_of_mem hx, PDPoly.augExp, Q.coeff_one_prod]
    have h0 := (Q.mem_aug_iff x).1 hx
    calc _ = (Q.e.repr x).sum fun k b ↦ b • Q.e k := Finsupp.sum_congr fun k hk ↦ by
            split_ifs with h
            · subst h; exact absurd h0 (Finsupp.mem_support_iff.1 hk)
            · rfl
      _ = x := by rw [← Finsupp.linearCombination_apply, Q.e.linearCombination_repr]
  · rw [Q.augDP_of_mem hx]; exact Q.coeff_prod_mem_aug _ n hn
  · rw [Q.augDP_of_mem (add_mem hx hy), Q.augExp_add, coeff_mul]
    simp only [Q.augDP_of_mem hx, Q.augDP_of_mem hy]
  · rw [Q.augDP_of_mem (Ideal.mul_mem_left _ a hx), Q.augDP_of_mem hx, Q.coeff_augExp_mul a hx]
  · rw [Q.augDP_of_mem hx, Q.augDP_of_mem hx, Q.augDP_of_mem hx]; exact (Q.isExpSer_augExp x).2 m n
  · rw [Q.augDP_of_mem (Q.e_succ_mem_aug k), Q.augExp_e, Q.coeff_expTerm (by omega), map_one, one_pow, one_mul]
end GlobalTheory.PDA
