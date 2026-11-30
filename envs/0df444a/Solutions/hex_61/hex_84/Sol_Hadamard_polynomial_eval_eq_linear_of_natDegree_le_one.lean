-- Prove2me | solution 1 for Hadamard.polynomial_eval_eq_linear_of_natDegree_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:52:20.159533+00:00
-- url     : https://prove2.me/submissions/beb45f5e-53ae-426c-be33-77d1f282b80f

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Filter Topology Set Metric
open Hadamard
namespace Hadamard
theorem _root_.solution (p : Polynomial ℂ) (hp : p.natDegree ≤ 1) :
    ∃ a b : ℂ, ∀ z : ℂ, p.eval z = a * z + b := by
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (p := p) hp
  refine ⟨a, b, ?_⟩
  intro z
  simp
end Hadamard
