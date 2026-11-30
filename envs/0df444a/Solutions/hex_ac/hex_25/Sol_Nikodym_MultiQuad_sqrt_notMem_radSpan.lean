-- Prove2me | solution 1 for Nikodym.MultiQuad.sqrt_notMem_radSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:08:10.123786+00:00
-- url     : https://prove2.me/submissions/b72dfde1-8782-448e-9d55-9cb89e670a15

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
import Theorems.hex_a8.hex_c4.Thm_Nikodym_MultiQuad_natCast_mem_radSpan
import Theorems.hex_f9.hex_f1.Thm_Nikodym_MultiQuad_inv_mem_radSpan
import Theorems.hex_3d.hex_d9.Thm_Nikodym_MultiQuad_exists_ratCast_eq_of_mem_radSpan_empty
import Theorems.hex_a7.hex_eb.Thm_Nikodym_MultiQuad_exists_add_mul_sqrt_of_mem_radSpan_insert
import Theorems.hex_d3.hex_db.Thm_Nikodym_MultiQuad_irrational_sqrt_of_squarefree

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution (s : Finset ℕ) :
    Admissible s → ∀ r : ℕ, 1 < r → Squarefree r → (∀ a ∈ s, Nat.Coprime r a) →
      Real.sqrt r ∉ radSpan s := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ r hr1 hsq _ hmem
    obtain ⟨q, hq⟩ := exists_ratCast_eq_of_mem_radSpan_empty hmem
    exact irrational_sqrt_of_squarefree hr1 hsq ⟨q, hq⟩
  | insert p t hp ih =>
    intro hadm r hr1 hsq hcop hmem
    have hadm' : Admissible t := hadm.mono (subset_insert p t)
    have hp1 : 1 < p := hadm.one_lt p (mem_insert_self p t)
    have hpsq : Squarefree p := hadm.squarefree p (mem_insert_self p t)
    have hpcop : ∀ a ∈ t, Nat.Coprime p a := fun a ha ↦
      hadm.coprime p (mem_insert_self p t) a (mem_insert_of_mem ha) (fun h ↦ hp (h ▸ ha))
    have hrp : Nat.Coprime r p := hcop p (mem_insert_self p t)
    have hrcop : ∀ a ∈ t, Nat.Coprime r a := fun a ha ↦ hcop a (mem_insert_of_mem ha)
    have ihp : Real.sqrt p ∉ radSpan t := ih hadm' p hp1 hpsq hpcop
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_mul_sqrt_of_mem_radSpan_insert hmem
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    -- squaring the relation
    have hsq_rel : (2 * a * b) * Real.sqrt p = (r : ℝ) - a * a - (p : ℝ) * (b * b) := by
      have h1 : (Real.sqrt r) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0
      have h2 : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0
      rw [hab] at h1
      linear_combination h1 - (b * b) * h2
    have hc : (r : ℝ) - a * a - (p : ℝ) * (b * b) ∈ radSpan t :=
      (radSpan t).sub_mem ((radSpan t).sub_mem (natCast_mem_radSpan t r) (mul_mem_radSpan ha ha))
        (mul_mem_radSpan (natCast_mem_radSpan t p) (mul_mem_radSpan hb hb))
    by_cases hab0 : a * b = 0
    · rcases mul_eq_zero.1 hab0 with ha0 | hb0
      · -- `√r = b √p`, so `√(p r) = b p ∈ L t`
        subst ha0
        have hpr1 : 1 < p * r := by nlinarith
        have hprsq : Squarefree (p * r) := Nat.squarefree_mul_iff.2 ⟨hrp.symm, hpsq, hsq⟩
        have hprcop : ∀ a ∈ t, Nat.Coprime (p * r) a := fun a ha ↦
          Nat.Coprime.mul_left (hpcop a ha) (hrcop a ha)
        refine ih hadm' (p * r) hpr1 hprsq hprcop ?_
        have : Real.sqrt ((p * r : ℕ) : ℝ) = b * (p : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul hp0, hab, zero_add, mul_comm b, ← mul_assoc,
            Real.mul_self_sqrt hp0, mul_comm]
        rw [this]
        exact mul_mem_radSpan hb (natCast_mem_radSpan t p)
      · -- `√r = a ∈ L t`
        subst hb0
        refine ih hadm' r hr1 hsq hrcop ?_
        rw [hab, zero_mul, add_zero]
        exact ha
    · -- `√p = c / (2ab) ∈ L t`
      refine ihp ?_
      have h2ab : (2 * a * b) ∈ radSpan t := by
        have := ratCast_mul_mem_radSpan (2 : ℚ) (mul_mem_radSpan ha hb)
        simpa [mul_assoc] using this
      have h2ab0 : (2 * a * b) ≠ 0 := by
        rw [mul_assoc]; exact mul_ne_zero two_ne_zero hab0
      have : Real.sqrt p = (2 * a * b)⁻¹ * ((r : ℝ) - a * a - (p : ℝ) * (b * b)) := by
        rw [← hsq_rel, ← mul_assoc, inv_mul_cancel₀ h2ab0, one_mul]
      rw [this]
      exact mul_mem_radSpan (inv_mem_radSpan h2ab) hc
end Nikodym.MultiQuad
