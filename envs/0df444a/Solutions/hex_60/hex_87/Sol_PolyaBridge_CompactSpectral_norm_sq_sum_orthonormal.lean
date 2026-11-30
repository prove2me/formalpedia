-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.norm_sq_sum_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:55:24.355851+00:00
-- url     : https://prove2.me/submissions/a19eb5eb-653f-4ff0-a978-23da4989294a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CompactSpectral
theorem _root_.solution {n : ℕ} {g : Fin n → H} (hg : Orthonormal ℝ g)
    (c : Fin n → ℝ) : ‖∑ i, c i • g i‖ ^ 2 = ∑ i, c i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [real_inner_smul_left, hg.inner_right_fintype c]
  simp only [pow_two]
end PolyaBridge.CompactSpectral
