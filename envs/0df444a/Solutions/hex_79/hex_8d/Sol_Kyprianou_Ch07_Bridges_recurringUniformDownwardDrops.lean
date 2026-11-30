-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.recurringUniformDownwardDrops
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:48:43.919951+00:00
-- url     : https://prove2.me/submissions/918e62b0-04e1-4c10-a90d-d093ba1ad9d6

import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
open Filter
set_option autoImplicit false

theorem solution (s : Nat → Real) (d : Real) (hd : 0<d)
    (h : ∀ N : Nat, ∃ n : Nat, N≤n ∧ ∀ k : Nat, n<k → s k≤s n-d) :
    Tendsto s atTop atBot := by
  obtain ⟨n0,_,h0⟩ := h 0
  have hStep : ∀ j : Nat, ∃ n : Nat, ∀ k : Nat, n≤k →
      s k≤s n0-(j:Real)*d := by
    intro j
    induction j with
    | zero =>
      refine ⟨n0+1,fun k hk => ?_⟩
      have hh := h0 k (by omega)
      simp only [Nat.cast_zero,zero_mul,sub_zero]
      linarith
    | succ j ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm,hdrop⟩ := h n
      refine ⟨m+1,fun k hk => ?_⟩
      have h1 := hn m hm
      have h2 := hdrop k (by omega)
      push_cast
      linarith
  apply tendsto_atBot.2
  intro b
  obtain ⟨j,hj⟩ := exists_nat_gt ((s n0-b)/d)
  obtain ⟨n,hn⟩ := hStep j
  filter_upwards [eventually_ge_atTop n] with k hk
  have hmul := (div_lt_iff₀ hd).1 hj
  linarith [hn k hk]
