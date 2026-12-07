-- Prove2me | solution 2 for FD1D.DyadicMass.succNode_natAdd_eq_rightNode
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:21:44.410628+00:00
-- url     : https://prove2.me/submissions/9870a058-8ae1-4eb7-b78c-ad8f4414e1d6

import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_45.hex_b9.Def_FD1D_Transport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Set MeasureTheory intervalIntegral
open FD1D.DyadicMass
theorem solution {L : ℕ} (d : Fin L)
    (v : Fin (2 ^ d.val)) :
    (⟨d.succ, childFinEquiv d.val (Fin.natAdd (2 ^ d.val) v)⟩ :
      CompleteHaarNode (L + 1)) = rightNode ⟨d, v⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
