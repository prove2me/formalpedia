-- Prove2me | solution 1 for star_apply_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:00:56.363413+00:00
-- url     : https://prove2.me/submissions/31a16e88-cdab-4870-943e-2b5d21d24605

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {e : ℂ}
    (he : ‖e‖ = 1) {k : E} (hk : U k = e • k) : star U k = conj e • k := by
  have h1 : star U (U k) = k := by
    rw [← ContinuousLinearMap.mul_apply, Unitary.star_mul_self_of_mem hU,
      ContinuousLinearMap.one_apply]
  rw [hk, map_smul] at h1
  have hce : conj e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
  calc star U k = (conj e * e) • star U k := by rw [hce, one_smul]
    _ = conj e • k := by rw [mul_smul, h1]
