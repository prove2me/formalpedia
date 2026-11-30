-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.sum_order_pairs_by_relative_order
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:43:12.246579+00:00
-- url     : https://prove2.me/submissions/efe8228e-9f33-4872-b15d-47d22b656ef9

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Nat

variable {K G : Type*}

theorem solution [Group G] [Fintype G] [AddCommMonoid K]
    (F : G → G → K) :
    (∑ a, ∑ b, F a b) = ∑ r, ∑ a, F a (a * r) := by
  classical
  calc
    (∑ a, ∑ b, F a b) = ∑ a, ∑ r, F a (a * r) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fintype.sum_equiv (Equiv.mulLeft a).symm _ _ (by
        intro b
        simp)
    _ = ∑ r, ∑ a, F a (a * r) := Finset.sum_comm
