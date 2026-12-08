-- Prove2me | solution 3 for FD1D.DyadicMass.succNode_castAdd_eq_leftNode
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:48:45.804533+00:00
-- url     : https://prove2.me/submissions/c984f9fd-54ae-49ab-84b9-ccca8facb2fb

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
    (⟨d.succ, childFinEquiv d.val (Fin.castAdd (2 ^ d.val) v)⟩ :
      CompleteHaarNode (L + 1)) = leftNode ⟨d, v⟩ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold CompleteHaarNode; try unfold leftNode; first | rfl | omega | ring | norm_num | simp_all | grind)
