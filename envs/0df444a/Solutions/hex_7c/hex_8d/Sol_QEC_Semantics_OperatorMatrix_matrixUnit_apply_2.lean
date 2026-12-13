-- Prove2me | solution 2 for QEC.Semantics.OperatorMatrix.matrixUnit_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:00:51.986725+00:00
-- url     : https://prove2.me/submissions/4a9975fc-9ee9-4a8f-a43d-06c64c39b973

import Mathlib
import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_d8.hex_9c.Def_QEC_Semantics_Channels_Choi
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
open QEC.Semantics.OperatorMatrix
variable {n : Nat} {H : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
theorem solution (b : OrthonormalBasis (Fin n) Complex H) (i j : Fin n) (x : H) :
    matrixUnit b i j x = inner Complex (b j) x • b i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold matrixUnit; try unfold inner; first | rfl | simp_all | ring | omega | grind | aesop)
