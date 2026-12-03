-- Prove2me | solution 1 for DiestelGraphTheory.triangulation_edges
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T00:11:43.39061+00:00
-- url     : https://prove2.me/submissions/a0de8463-4522-45c4-8d32-d169adcdaa30
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean.Elab.Tactic.Omega
import Theorems.hex_d6.hex_61.Thm_DiestelGraphTheory_euler_formula
import Theorems.hex_43.hex_51.Thm_DiestelGraphTheory_triangulation_connected
import Theorems.hex_1c.hex_99.Thm_DiestelGraphTheory_triangulation_face_edge_incidence

open DiestelGraphTheory

theorem solution (G : PlaneGraph) (hG : G.IsTriangulation) :
    Nat.card G.E = 3 * Nat.card G.V - 6 := by
  have connected := triangulation_connected G hG
  have euler := euler_formula G connected
  have incidence := triangulation_face_edge_incidence G hG
  omega
