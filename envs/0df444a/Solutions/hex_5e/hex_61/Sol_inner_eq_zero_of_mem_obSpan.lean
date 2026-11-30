-- Prove2me | solution 1 for inner_eq_zero_of_mem_obSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:06:22.262529+00:00
-- url     : https://prove2.me/submissions/d5ee131f-be4b-400b-ae01-f6d991d4f5dd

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
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ F)
    (s : Finset ι) {x : F} (hx : x ∈ obSpan u s) {j : ι} (hj : j ∉ s) :
    ⟪u j, x⟫_ℂ = 0 := by
  unfold obSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    have hne : j ≠ i := fun h => by subst h; exact hj hi
    simp [hne]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]
