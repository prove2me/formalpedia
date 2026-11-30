-- Prove2me | solution 1 for PeterfalviProblem.inv_mul_pow_three_eq_one_of_commute_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:27.949419+00:00
-- url     : https://prove2.me/submissions/19f374ed-d00f-490d-a5a6-d5a0822c1195

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Theorems.hex_0f.hex_e9.Thm_PeterfalviProblem_pow_three_eq_conj_mul

set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {x c g : G}
namespace PeterfalviProblem
theorem _root_.solution (hg : g ^ 3 = 1) (hgx : (g * x) ^ 3 = 1)
    (hcomm : x * (g⁻¹ * x * g) = (g⁻¹ * x * g) * x) : (x⁻¹ * g) ^ 3 = 1 := by
  -- `x^{g²} · (x^g · x) = 1`.
  have h1 : g⁻¹ * (g⁻¹ * x * g) * g * ((g⁻¹ * x * g) * x) = 1 := by
    rw [← pow_three_eq_conj_mul hg x]; exact hgx
  -- Cyclic shift: `x · x^{g²} · x^g = 1`.
  have h2 : x * (g⁻¹ * (g⁻¹ * x * g) * g) * (g⁻¹ * x * g) = 1 := by
    have := h1
    rw [mul_assoc] at this
    have hx1 : g⁻¹ * (g⁻¹ * x * g) * g * (g⁻¹ * x * g) = x⁻¹ := by
      rw [← mul_one (g⁻¹ * (g⁻¹ * x * g) * g * (g⁻¹ * x * g)), ← mul_inv_cancel x,
        ← mul_assoc, ← mul_assoc, ← mul_assoc]
      simp only [← mul_assoc] at this ⊢
      rw [this, one_mul]
    calc x * (g⁻¹ * (g⁻¹ * x * g) * g) * (g⁻¹ * x * g)
        = x * (g⁻¹ * (g⁻¹ * x * g) * g * (g⁻¹ * x * g)) := by rw [mul_assoc]
      _ = x * x⁻¹ := by rw [hx1]
      _ = 1 := mul_inv_cancel x
  -- The `g`-conjugate of the commutation hypothesis swaps the last two factors.
  have hcomm' : (g⁻¹ * x * g) * (g⁻¹ * (g⁻¹ * x * g) * g) =
      (g⁻¹ * (g⁻¹ * x * g) * g) * (g⁻¹ * x * g) := by
    have := congrArg (fun z => g⁻¹ * z * g) hcomm
    simpa [mul_assoc] using this
  have h3 : x * (g⁻¹ * x * g) * (g⁻¹ * (g⁻¹ * x * g) * g) = 1 := by
    rw [mul_assoc, hcomm', ← mul_assoc]; exact h2
  -- Read this as `(g x⁻¹)³ = 1`, then conjugate by `x`.
  have h4 : (g * x⁻¹) ^ 3 = 1 := by
    rw [pow_three_eq_conj_mul hg x⁻¹]
    have hid : g⁻¹ * (g⁻¹ * x⁻¹ * g) * g * ((g⁻¹ * x⁻¹ * g) * x⁻¹)
        = (x * (g⁻¹ * x * g) * (g⁻¹ * (g⁻¹ * x * g) * g))⁻¹ := by group
    rw [hid, h3, inv_one]
  calc (x⁻¹ * g) ^ 3 = x⁻¹ * (g * x⁻¹) ^ 3 * x := by
        simp only [pow_succ, pow_zero, one_mul]; group
    _ = 1 := by rw [h4]; group
end PeterfalviProblem
