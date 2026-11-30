-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.coeff_augExp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:54:32.767841+00:00
-- url     : https://prove2.me/submissions/33c5c02b-cbdf-4418-80c2-bc47be250a4e

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_a3.hex_c8.Thm_GlobalTheory_PDA_PDPoly_isExpSer_augExp
import Theorems.hex_25.hex_6a.Thm_GlobalTheory_PDA_PDPoly_augExp_add
import Theorems.hex_e7.hex_77.Thm_GlobalTheory_PDA_PDPoly_augExp_zero
import Theorems.hex_19.hex_13.Thm_GlobalTheory_PDA_PDPoly_coeff_augExp_smul_e_mul_e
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
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (a : Q.P) {x : Q.P} (hx : x ∈ Q.aug) (n : ℕ) :
    coeff n (Q.augExp (a * x)) = a ^ n * coeff n (Q.augExp x) := by

  have hsum : ∀ y : Q.P, ∀ s : Finset ℕ, ∀ f : ℕ → Q.P,
      (∀ i ∈ s, ∀ n, coeff n (Q.augExp (f i * y)) = f i ^ n * coeff n (Q.augExp y)) →
      ∀ n, coeff n (Q.augExp ((∑ i ∈ s, f i) * y)) = (∑ i ∈ s, f i) ^ n * coeff n (Q.augExp y) := by
    intro y s f hf
    refine Finset.sum_induction _ (fun a ↦ ∀ n, coeff n (Q.augExp (a * y)) = a ^ n * coeff n (Q.augExp y))
      ?_ ?_ hf
    · intro a a' ha ha' n
      rw [add_mul, Q.augExp_add, coeff_mul, (Commute.all a a').add_pow', Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [ha, ha', nsmul_eq_mul,
        show a ^ z.1 * coeff z.1 (Q.augExp y) * (a' ^ z.2 * coeff z.2 (Q.augExp y)) =
          a ^ z.1 * a' ^ z.2 * (coeff z.1 (Q.augExp y) * coeff z.2 (Q.augExp y)) by ring,
        (Q.isExpSer_augExp y).2, hz]
      ring
    · intro n
      rw [zero_mul, Q.augExp_zero, coeff_one]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(Q.isExpSer_augExp y).1]
      · simp [hn]

  have hgen : ∀ k a n, coeff n (Q.augExp (a * Q.e (k + 1))) = a ^ n * coeff n (Q.augExp (Q.e (k + 1))) := by
    intro k a
    rw [← Q.e.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
    exact hsum _ _ _ fun m _ n ↦ Q.coeff_augExp_smul_e_mul_e _ m (by omega) n
  revert a n
  refine Submodule.span_induction (p := fun x _ ↦ ∀ a n, coeff n (Q.augExp (a * x)) = a ^ n * coeff n (Q.augExp x))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩; exact hgen k
  · intro a n
    rw [mul_zero, Q.augExp_zero, coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  · intro x y _ _ hx hy a n
    rw [mul_add, Q.augExp_add, Q.augExp_add, coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
    rw [hx, hy, ← hz, pow_add]; ring
  · intro r x _ hx a n
    rw [smul_eq_mul, ← mul_assoc, hx (a * r) n, hx r n, mul_pow, mul_assoc]
end PDPoly
end GlobalTheory.PDA
