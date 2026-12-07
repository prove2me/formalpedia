-- Prove2me | solution 2 for Scott1972.ContinuousLattice.coconeInf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:53.550729+00:00
-- url     : https://prove2.me/submissions/ab0329a9-152c-46aa-bee2-0a8392949531

import Definitions.hex_39.hex_a4.Def_Scott1972_ContinuousLattice_Theorem212
import Mathlib.Order.GaloisConnection.Basic
import Definitions.hex_7d.hex_fa.Def_Scott1972_ContinuousLattice_InverseLimits
set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Set
universe u
variable (D : ℕ → Type u) [∀ n, CompleteLattice (D n)]
variable (P : ∀ n, IsContinuousLatticeProjection (D n) (D (n + 1)))
variable {D' : Type*} [CompleteLattice D']
theorem solution (f : ∀ n, ScottMap (D n) D') (x : InverseLimit D P) :
    coconeInf D P f x = ⨆ n, f n (x.1 n) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
