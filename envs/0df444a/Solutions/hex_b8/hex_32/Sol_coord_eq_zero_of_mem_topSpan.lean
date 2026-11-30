-- Prove2me | solution 1 for coord_eq_zero_of_mem_topSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:30.102617+00:00
-- url     : https://prove2.me/submissions/fa98e7b0-3ed3-4b34-96bb-5a73542e2e69

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
theorem _root_.solution (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    {x : F} (hx : x ∈ topSpan hT hn k) (j : Fin n) (hj : k < j) :
    ⟪hT.eigenvectorBasis hn j, x⟫_ℂ = 0 := by
  unfold topSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hy
    have hne : j ≠ i := fun h => by subst h; exact absurd hi (not_le.mpr hj)
    simp [hne]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]
