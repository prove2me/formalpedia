-- Prove2me | solution 1 for GlobalTheory.PDA.Model.mem_ext_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:27:42.219212+00:00
-- url     : https://prove2.me/submissions/2d956e81-419e-40ca-b2c1-9ff1bcbc7a7b

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_35.hex_90.Thm_GlobalTheory_PDA_Model_repr_mul_succ
import Theorems.hex_5c.hex_44.Thm_GlobalTheory_PDA_PDPoly_algebraMap_mem_ext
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
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution (Q : PDPoly B) (p : Q.P) : p ∈ Q.ext J ↔ Q.e.repr p 0 ∈ J := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    have h1 : ∀ q, Q.e.repr (q * a) 0 ∈ J := by
      refine Submodule.span_induction (p := fun a _ ↦ ∀ q, Q.e.repr (q * a) 0 ∈ J) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨j, hj, rfl⟩ q
        rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact J.mul_mem_right _ hj
      · simp
      · intro x y _ _ hx hy q; rw [mul_add, map_add]; exact add_mem (hx q) (hy q)
      · intro r x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    have h2 : ∀ q, Q.e.repr (q * b) 0 = 0 := by
      refine Submodule.span_induction (p := fun a _ ↦ ∀ q, Q.e.repr (q * a) 0 = 0) ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨j, rfl⟩ q; exact repr_mul_succ Q q j
      · simp
      · intro x y _ _ hx hy q; rw [mul_add, map_add, Finsupp.add_apply, hx, hy, add_zero]
      · intro r x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    have h1' := h1 1
    have h2' := h2 1
    rw [one_mul] at h1' h2'
    rw [map_add, Finsupp.add_apply, h2', add_zero]; exact h1'
  · intro h
    rw [← Q.e.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Ideal.sum_mem _ fun n _ ↦ ?_
    rw [Algebra.smul_def]
    rcases n with _ | n
    · exact Ideal.mul_mem_right _ _ (Q.algebraMap_mem_ext h)
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Q.e_succ_mem_aug n))
end GlobalTheory.PDA.Model
