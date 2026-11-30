-- Prove2me | solution 1 for DensityHalesJewett.Line.baseEncode_isArithmeticProgression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:25.618897+00:00
-- url     : https://prove2.me/submissions/e8240a89-e54c-4a18-9a7c-2ac0fc1e3f39

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Line
namespace DensityHalesJewett.Line
theorem _root_.solution {k m : ℕ} (hk : 1 ≤ k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    ∃ P : Combinatorics.ArithmeticProgression ℕ k,
      ∀ a, P.term a = (finFunctionFinEquiv (l a) : ℕ) := by
  let d := ∑ i : Fin m, if l.idxFun i = none then k ^ (i : ℕ) else 0
  refine ⟨
    { start := (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ)
      diff := d
      diff_ne_zero := ?_ }, ?_⟩
  · refine Nat.ne_of_gt (Finset.sum_pos' ?_ ?_)
    · intro i _
      exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := l.proper
      exact ⟨i, Finset.mem_univ i, by simp [hi, Nat.zero_lt_of_lt hk]⟩
  · intro a
    change (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ) + (a : ℕ) • d
      = (finFunctionFinEquiv (l a) : ℕ)
    simp only [finFunctionFinEquiv_apply]
    rw [nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hli : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hli]
end DensityHalesJewett.Line
