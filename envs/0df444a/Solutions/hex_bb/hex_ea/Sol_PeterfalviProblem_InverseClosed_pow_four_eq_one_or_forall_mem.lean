-- Prove2me | solution 1 for PeterfalviProblem.InverseClosed.pow_four_eq_one_or_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:11.575815+00:00
-- url     : https://prove2.me/submissions/4ee98657-f25e-4c4d-88d9-2b96985c2ab7

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Theorems.hex_0c.hex_06.Thm_PeterfalviProblem_InverseClosed_subfield_eq_bot_or_top

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.InverseClosed
variable {F : Type*} [Field F]
variable (W : AddSubgroup F)
variable [Fintype F] {p q : ℕ} [Fact p.Prime] [CharP F p]
namespace PeterfalviProblem.InverseClosed
theorem _root_.solution (hinv : ∀ w ∈ W, w⁻¹ ∈ W) (hp : p = 3) (hq : q.Prime)
    (hcard : Fintype.card F = p ^ q) {s : F} (hs : s ∈ W) (hs0 : s ≠ 0) :
    s ^ 4 = 1 ∨ ∀ x : F, x ∈ W := by
  have h3 : (3 : F) = 0 := by
    have := CharP.cast_eq_zero F p
    rw [hp] at this
    exact_mod_cast this
  rcases subfield_eq_bot_or_top hq hcard (scaledSubfield W hinv h3 hs hs0) with hbot | htop
  · left
    have hsinv : s⁻¹ ∈ W := hinv _ hs
    have hv : s⁻¹ * s⁻¹ ∈ scaledSubfield W hinv h3 hs hs0 := by
      change s * (s⁻¹ * s⁻¹) ∈ W
      have hrw : s * (s⁻¹ * s⁻¹) = s⁻¹ := by
        field_simp
      rw [hrw]
      exact hsinv
    rw [hbot] at hv
    have hpow : (s⁻¹ * s⁻¹) ^ p = s⁻¹ * s⁻¹ := (Subfield.mem_bot_iff_pow_eq_self F p).mp hv
    rw [hp] at hpow
    have hfac : (s⁻¹) ^ 2 * ((s⁻¹) ^ 4 - 1) = 0 := by linear_combination hpow
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero hs0))
    · have h1 : (s ^ 4)⁻¹ = 1 := by
        rw [← inv_pow]
        linear_combination h
      exact inv_eq_one.mp h1
  · right
    intro x
    have hx : x * s⁻¹ ∈ scaledSubfield W hinv h3 hs hs0 := htop ▸ Subfield.mem_top _
    have hmem : s * (x * s⁻¹) ∈ W := hx
    have hrw : s * (x * s⁻¹) = x := by
      field_simp
    rwa [hrw] at hmem
end PeterfalviProblem.InverseClosed
