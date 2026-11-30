-- Prove2me | solution 1 for inner_blockSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:18.050832+00:00
-- url     : https://prove2.me/submissions/60ce43b7-325e-4c5d-86af-cac6ad37e488

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (u : OrthonormalBasis ι ℂ F)
    (Z : Finset ι) (x : F) (j : ι) :
    ⟪u j, ∑ i ∈ Z, ⟪u i, x⟫_ℂ • u i⟫_ℂ = if j ∈ Z then ⟪u j, x⟫_ℂ else 0 := by
  simp only [inner_sum, inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
