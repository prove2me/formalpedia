-- Prove2me | solution 1 for EquivalencePrinciple.normal_value
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:44.500622+00:00
-- url     : https://prove2.me/submissions/9b25038b-11ba-4ebb-bc27-5a01f6f370c1

import Definitions.hex_ed.hex_6e.Def_EquivalencePrinciple
import Mathlib
import Mathlib.Tactic

namespace EquivalencePrinciple

open Matrix

/-- Milestone (entry rung): zeroth-order local flatness.  At every point of a
metric spacetime the metric is congruent to the Minkowski diagonal by an
invertible linear change of coordinates — the carried Lorentz-signature
witness.  This is the trivial half of the local equivalence of a gravitational
field and an accelerated frame: the metric value itself can always be made
Minkowski; the content of the equivalence principle is that the first-order
corrections can be removed too (see `local_minkowski_first_order`). -/
theorem _root_.solution (S : Spacetime) (p : Sp) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, IsUnit B.det ∧
      Bᵀ * (Matrix.of fun i j => S.g p i j) * B = Matrix.diagonal minkowskiDiag  := by
  intros
  exact S.hB p


end EquivalencePrinciple
