-- Prove2me | solution 1 for Csg.MatrixGame.value_eq_of_forall_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T22:35:05.785708+00:00
-- url     : https://prove2.me/submissions/b4d05f90-b172-4430-8bc6-c3475e81092a

import Definitions.hex_d8.hex_e2.Def_Csg_BoundedReachability
import Definitions.hex_02.hex_38.Def_Csg_MatchingPennies
import Definitions.hex_24.hex_34.Def_Csg_RockPaperScissors
import Theorems.hex_0d.hex_95.Thm_Csg_MatrixGame_le_value_of_forall_le
import Theorems.hex_7e.hex_44.Thm_Csg_MatrixGame_value_le_of_forall_le


set_option autoImplicit true
open Csg Csg.MatrixGame
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [DecidableEq I]
  [DecidableEq J] (G : MatrixGame I J)
namespace Csg.MatrixGame
theorem _root_.solution {c : ℝ} (h : ∀ i j, G.A i j = c) : G.value = c :=
  le_antisymm (G.value_le_of_forall_le fun i j => (h i j).le)
    (G.le_value_of_forall_le fun i j => (h i j).ge)
end Csg.MatrixGame
