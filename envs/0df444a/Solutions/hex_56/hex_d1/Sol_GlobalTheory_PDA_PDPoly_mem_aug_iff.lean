-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.mem_aug_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:16.876978+00:00
-- url     : https://prove2.me/submissions/b5e80e62-61ea-4e1f-a41b-08dbf2fd475d

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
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
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (p : Q.P) : p ∈ Q.aug ↔ Q.e.repr p 0 = 0 := by
  have hms : ∀ (q : Q.P) (n : ℕ), Q.e.repr (q * Q.e (n + 1)) 0 = 0 := by
    intro q n
    have : (Q.e.coord 0) ∘ₗ LinearMap.mulRight B (Q.e (n + 1)) = 0 := by
      refine Q.e.ext fun m ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Q.e_mul, ← nsmul_eq_mul, map_nsmul,
        LinearMap.zero_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
      rw [Finsupp.single_eq_of_ne (by omega), smul_zero]
    exact LinearMap.congr_fun this q
  constructor
  · intro h
    have h2 : ∀ q, Q.e.repr (q * p) 0 = 0 := by
      refine Submodule.span_induction (p := fun a _ ↦ ∀ q, Q.e.repr (q * a) 0 = 0) ?_ ?_ ?_ ?_ h
      · rintro _ ⟨j, rfl⟩ q; exact hms q j
      · simp
      · intro x y _ _ hx hy q; rw [mul_add, map_add, Finsupp.add_apply, hx, hy, add_zero]
      · intro r x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    simpa using h2 1
  · intro h
    rw [← Q.e.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Ideal.sum_mem _ fun n hn ↦ ?_
    rcases n with _ | n
    · exact absurd h (Finsupp.mem_support_iff.1 hn)
    · rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Q.e_succ_mem_aug n)
end PDPoly
end GlobalTheory.PDA
