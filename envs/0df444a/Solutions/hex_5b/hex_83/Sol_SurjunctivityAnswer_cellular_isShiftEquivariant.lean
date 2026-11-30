-- Prove2me | solution 1 for SurjunctivityAnswer.cellular_isShiftEquivariant
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:29:10.522951+00:00
-- url     : https://prove2.me/submissions/1d5e6143-37c9-4906-838f-78870f312ef6

import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Definitions.hex_e3.hex_e9.Def_OddKaplansky
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Constructions

namespace SurjunctivityAnswer

theorem _root_.solution (K G : Type) [Field K] [Group G]
    (d : MonoidAlgebra K G) :
    GottschalkSurjunctivity.IsShiftEquivariant G (OAI.OddKaplansky.cellular d) := by
  intro h x
  funext g
  simp only [OAI.OddKaplansky.cellular, GottschalkSurjunctivity.shift_apply, mul_assoc]


end SurjunctivityAnswer
