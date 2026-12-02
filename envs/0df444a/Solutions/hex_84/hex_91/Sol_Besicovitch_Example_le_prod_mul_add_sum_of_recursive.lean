-- Prove2me | solution 1 for Besicovitch.Example.le_prod_mul_add_sum_of_recursive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:54.16659+00:00
-- url     : https://prove2.me/submissions/70c62421-ad89-4a22-8f76-451f17b19077

module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SumOverResidueClass
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion

set_option autoImplicit false
@[expose] public section
public section
open Filter Finset Topology
open Besicovitch Besicovitch.Example
variable {u a e : ℕ → ℝ}
namespace Besicovitch.Example
theorem _root_.solution (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) (he : ∀ n, 0 ≤ e n)
    (h : ∀ n, u (n + 1) ≤ (1 - a (n + 1)) * u n + e (n + 1)) (N : ℕ) :
    ∀ n, N ≤ n →
      u n ≤ (∏ k ∈ Ioc N n, (1 - a k)) * u N + ∑ k ∈ Ioc N n, e k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hNn ih =>
    have hprod : 0 ≤ ∏ k ∈ Ioc N n, (1 - a k) := prod_nonneg fun k _ ↦ by linarith [ha1 k]
    have h1a : 0 ≤ 1 - a (n + 1) := by linarith [ha1 (n + 1)]
    rw [Finset.prod_Ioc_succ_top hNn, Finset.sum_Ioc_succ_top hNn]
    calc u (n + 1) ≤ (1 - a (n + 1)) * u n + e (n + 1) := h n
      _ ≤ (1 - a (n + 1)) * ((∏ k ∈ Ioc N n, (1 - a k)) * u N + ∑ k ∈ Ioc N n, e k) +
            e (n + 1) := by gcongr
      _ ≤ (∏ k ∈ Ioc N n, (1 - a k)) * (1 - a (n + 1)) * u N +
            (∑ k ∈ Ioc N n, e k + e (n + 1)) := by
          have hsum : 0 ≤ ∑ k ∈ Ioc N n, e k := sum_nonneg fun k _ ↦ he k
          have : (1 - a (n + 1)) * ∑ k ∈ Ioc N n, e k ≤ ∑ k ∈ Ioc N n, e k :=
            mul_le_of_le_one_left hsum (by linarith [ha (n + 1)])
          nlinarith [hu N]
end Besicovitch.Example
